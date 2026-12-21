import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P039_1955D_inaccurate_subsequence_search_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def minimum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) ,
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) ,
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
)

noncomputable def minimum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) ,
  (a = (z_min (a) (b)))

noncomputable def minimum_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) ,
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) ,
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
)

noncomputable def minimum_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) ,
  (b = (z_min (a) (b)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((INT_MIN) <= ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data)))
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data)))
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "matched" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  ((( &( "matched" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "matched" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
)

noncomputable def solver_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ”

noncomputable def solver_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= (matched - retval)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ ((i - m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - m)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= (matched - retval)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
)

noncomputable def solver_safety_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ”

noncomputable def solver_safety_wit_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((((matched - retval) + retval_2) - retval_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((matched - retval) + retval_2) - retval_3)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((((matched - retval) + retval_2) - retval_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((matched - retval) + retval_2) - retval_3)) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((((matched - retval) + retval_2) - retval_3) <= INT_MAX) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= (((matched - retval) + retval_2) - retval_3)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= INT_MAX) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((INT_MIN) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** (intArray.full b m b_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((((matched - retval) + retval_2) - retval_3) + retval_4)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data)))
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data)))
  ** (intArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (b_data)) need_data) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (b_data)) ((@repeat_Z Int) ((0 : Int)) (1000001))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (b_data)) ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data)))
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (b_data)) need_data_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (b_data)) ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (b_data)) ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data_2 : (List Int), EX have_data : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) have_data) ” &&
  “ (TableMatchScore need_data_2 have_data (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  TT && emp 
|--
  “ (TableMatchScore need_data ((@repeat_Z Int) ((0 : Int)) (1000001)) (0 : Int)) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) ((@repeat_Z Int) ((0 : Int)) (1000001))) ” &&
  “ (FrequencyTable b_data need_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (TableMatchScore need_data ((@repeat_Z Int) ((0 : Int)) (1000001)) (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (FrequencyTable b_data need_data)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= ((matched - retval) + retval_2)) ” &&
  “ (((matched - retval) + retval_2) <= (i + 1)) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((matched - retval) + retval_2)) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) ((matched - retval) + retval_2)) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data))) ” &&
  “ (((matched - retval) + retval_2) <= (i + 1)) ” &&
  “ ((0 : Int) <= ((matched - retval) + retval_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) ((matched - retval) + retval_2))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (((matched - retval) + retval_2) <= (i + 1))

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  ((0 : Int) <= ((matched - retval) + retval_2))

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= ((m - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((m - m) + 1) (answer + 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m) + 1) ((0 : Int) + 1)) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (CountedGoodWindows k values b_data ((m - m) + 1) ((0 : Int) + 1))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((m - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((m - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m) + 1) (0 : Int)) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (CountedGoodWindows k values b_data ((m - m) + 1) (0 : Int))

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= (((i + 1) - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) (answer + 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) (answer + 1)) ” &&
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data))))) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (CountedGoodWindows k values b_data (((i + 1) - m) + 1) (answer + 1))

noncomputable def solver_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4))

noncomputable def solver_entail_wit_6_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))

noncomputable def solver_entail_wit_6_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (((i + 1) - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) answer) ” &&
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data))))) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (CountedGoodWindows k values b_data (((i + 1) - m) + 1) answer)

noncomputable def solver_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4))

noncomputable def solver_entail_wit_6_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))

noncomputable def solver_entail_wit_6_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX original_have : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values (0 : Int) have_data_2) ” &&
  “ (TableMatchScore need_data_2 original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_have : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (values))) ” &&
  “ (answer <= ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data))) + 1)) ” &&
  “ (FrequencyTable ((@sublist Int) ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data)))) (((@Zlength Int) (values))) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values (0 : Int) have_data) ” &&
  “ (TableMatchScore need_data original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data))) + 1) answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
|--
  EX need_data_2 : (List Int), EX original_have_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have_2) ” &&
  “ (ClearedByPrefix original_have_2 values (i + 1) have_data_2) ” &&
  “ (TableMatchScore need_data_2 original_have_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_have_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (values))) ” &&
  “ (FrequencyTable ((@sublist Int) ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data)))) (((@Zlength Int) (values))) (values)) original_have_2) ” &&
  “ (ClearedByPrefix original_have_2 values (i + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data))) ” &&
  “ (TableMatchScore need_data original_have_2 matched) ”
  &&  emp
)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX original_need : (List Int), EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data (0 : Int) need_data_2) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_need : (List Int),
  “ (have_data = ((@repeat_Z Int) ((0 : Int)) (1000001))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (b_data))) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data (0 : Int) need_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data)))
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX original_need_2 : (List Int), EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need_2) ” &&
  “ (ClearedByPrefix original_need_2 b_data (i + 1) need_data_2) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_need_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (b_data))) ” &&
  “ (FrequencyTable b_data original_need_2) ” &&
  “ (ClearedByPrefix original_need_2 b_data (i + 1) ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data))) ”
  &&  emp
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.Spec  k values b_data answer) ”
  &&  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.Spec  k values b_data answer) ” &&
  “ (need_data = ((@repeat_Z Int) ((0 : Int)) (1000001))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.Spec  k values b_data answer)

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (need_data = ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i b_data (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth i b_data (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "need" ) ) (Znth i b_data (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = (0 : Int))) (PreH15 : (FrequencyTable b_data need_data)) (PreH16 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH17 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = (0 : Int))) (PreH15 : (FrequencyTable b_data need_data)) (PreH16 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH17 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) have_data (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = (0 : Int))) (PreH15 : (FrequencyTable b_data need_data)) (PreH16 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH17 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "need" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = (0 : Int))) (PreH15 : (FrequencyTable b_data need_data)) (PreH16 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH17 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) have_data (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (((( &( "need" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= i) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((a + ((i - m) * sizeof(INT)))) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** (intArray.missing_i a (i - m) (0 : Int) n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "need" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "have" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "need" ) ) + ((Znth (i - m) values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth (i - m) values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full b m b_data)
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full b m b_data)
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "need" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))))
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (((( &( "need" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))
  ** (intArray.missing_i ( &( "need" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
|--
  “ (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data) ” &&
  “ (TableMatchScore need_data have_data matched) ” &&
  “ (CountedGoodWindows k values b_data ((i - m) + 1) answer) ”
  &&  (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values i have_data) ” &&
  “ (TableMatchScore need_data original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 have_data)
|--
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values i have_data) ” &&
  “ (TableMatchScore need_data original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (((( &( "have" ) ) + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "have" ) ) (Znth i values (0 : Int)) (0 : Int) 1000001 have_data)
  ** (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full a n values)
  ** (intArray.full b m b_data)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data i need_data) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i b_data (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))

noncomputable def solver_partial_solve_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "need" ) ) 1000001 need_data)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (i < m) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data i need_data) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "need" ) ) (Znth i b_data (0 : Int)) (0 : Int) 1000001 need_data)
  ** (intArray.full b m b_data)
  ** (intArray.full a n values)
  ** (intArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34 (programVariables := programVariables)
  proof_of_minimum_return_wit_1 : minimum_return_wit_1 (programVariables := programVariables)
  proof_of_minimum_return_wit_2 : minimum_return_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal
