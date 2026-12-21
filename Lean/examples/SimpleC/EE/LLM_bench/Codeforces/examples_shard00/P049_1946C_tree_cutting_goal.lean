import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P049_1946C_tree_cutting_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (intArray.seg size_p (0 : Int) (i + 1) (initialized ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (intArray.seg size_p (0 : Int) (i + 1) (initialized ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "components" ) )) # Int |->_)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "oi" ) )) # Int |->_)
  ** ((( &( "components" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  “ ((nv - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nv - 1)) ”

noncomputable def feasible_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "oi" ) )) # Int |->_)
  ** ((( &( "components" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : ((-1) <= oi)) (PreH4 : (oi < nv)) (PreH5 : ((0 : Int) <= components)) (PreH6 : (components <= ((nv - 1) - oi))) (PreH7 : (((@Zlength Int) (sizes)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH9 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (RootedOrderModel nv edges parent_data order_data)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH14 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ ((components + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (components + 1)) ”

noncomputable def feasible_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) ”
)

noncomputable def feasible_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) ”

noncomputable def feasible_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) ”

noncomputable def feasible_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) ”

noncomputable def feasible_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((oi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (oi - 1)) ”

noncomputable def feasible_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((oi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (oi - 1)) ”

noncomputable def feasible_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((oi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (oi - 1)) ”

noncomputable def feasible_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((oi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (oi - 1)) ”

noncomputable def feasible_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi < (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi < (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
)

noncomputable def feasible_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi < (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((kv + 1) <= INT_MAX) ”

noncomputable def feasible_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi < (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((INT_MIN) <= (kv + 1)) ”

noncomputable def feasible_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi < (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  EX initialized : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ (SizeInitializationState nv (0 : Int) initialized) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) (0 : Int) initialized)
  ** (intArray.undef_seg size_p (0 : Int) nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  TT && emp 
|--
  “ (SizeInitializationState nv (0 : Int) (@List.nil Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (SizeInitializationState nv (0 : Int) (@List.nil Int))

noncomputable def feasible_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (intArray.seg size_p (0 : Int) (i + 1) (initialized ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
|--
  EX initialized_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ (SizeInitializationState nv (i + 1) initialized_2) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) (i + 1) initialized_2)
  ** (intArray.undef_seg size_p (i + 1) nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  TT && emp 
|--
  “ (SizeInitializationState nv (i + 1) (initialized ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (SizeInitializationState nv (i + 1) (initialized ++ (1 :: (@List.nil Int))))

noncomputable def feasible_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  EX sizes : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (nv - 1)) ” &&
  “ ((nv - 1) < nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((nv - 1) - (nv - 1))) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ ((((nv - 1) >= (0 : Int)) ∧ ((Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (nv - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (nv - 1) (0 : Int) parent_data order_data sizes) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  EX sizes : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (nv - 1)) ” &&
  “ ((nv - 1) < nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((nv - 1) - (nv - 1))) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ ((((nv - 1) >= (0 : Int)) ∧ ((Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (nv - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (nv - 1) (0 : Int) parent_data order_data sizes) ”
  &&  (intArray.full size_p nv sizes)
)

noncomputable def feasible_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1) < nv) ” &&
  “ ((0 : Int) <= (components + 1)) ” &&
  “ ((components + 1) <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes))))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))) = nv) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))

noncomputable def feasible_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) <= nv))

noncomputable def feasible_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) <= nv)))

noncomputable def feasible_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))) = nv)

noncomputable def feasible_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1) < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))) = nv) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))

noncomputable def feasible_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) <= nv))

noncomputable def feasible_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) <= nv)))

noncomputable def feasible_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))) = nv)

noncomputable def feasible_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1) < nv) ” &&
  “ ((0 : Int) <= (components + 1)) ” &&
  “ ((components + 1) <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) = nv) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))

noncomputable def feasible_entail_wit_4_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= nv))

noncomputable def feasible_entail_wit_4_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) <= nv)))

noncomputable def feasible_entail_wit_4_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) = nv)

noncomputable def feasible_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1) < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes)

noncomputable def feasible_entail_wit_4_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv))

noncomputable def feasible_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components < (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components < (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ”
  &&  emp
)

noncomputable def feasible_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components < (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum))

noncomputable def feasible_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components >= (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components >= (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ”
  &&  emp
)

noncomputable def feasible_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components >= (kv + 1))) (PreH2 : (oi < (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum))

noncomputable def feasible_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)
  ** (intArray.undef_seg size_p i nv)
|--
  “ (i < nv) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ (SizeInitializationState nv i initialized) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ”
  &&  (((size_p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.seg size_p (0 : Int) i initialized)

noncomputable def feasible_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi >= (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.full size_p nv sizes)
|--
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((order_p + (oi * sizeof(INT)))) # Int |-> ((Znth oi order_data (0 : Int))))
  ** (intArray.missing_i order_p oi (0 : Int) nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)

noncomputable def feasible_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi >= (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi < nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
|--
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))))
  ** (intArray.missing_i size_p (Znth oi order_data (0 : Int)) (0 : Int) nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)

noncomputable def feasible_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i size_p (Znth oi order_data (0 : Int)) (0 : Int) nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)

noncomputable def feasible_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((parent_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))))
  ** (intArray.missing_i parent_p (Znth oi order_data (0 : Int)) (0 : Int) nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH2 : (oi >= (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi < nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((parent_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))))
  ** (intArray.missing_i parent_p (Znth oi order_data (0 : Int)) (0 : Int) nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((parent_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))))
  ** (intArray.missing_i parent_p (Znth oi order_data (0 : Int)) (0 : Int) nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((parent_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))))
  ** (intArray.missing_i parent_p (Znth oi order_data (0 : Int)) (0 : Int) nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))))
  ** (intArray.missing_i size_p (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))))
  ** (intArray.missing_i size_p (Znth oi order_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i size_p (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full parent_p nv parent_data)
  ** (intArray.full size_p nv sizes)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int))))
  ** (intArray.missing_i size_p (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) (0 : Int) nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth oi order_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))))
  ** (intArray.missing_i size_p (Znth oi order_data (0 : Int)) (0 : Int) nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def feasible_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi < nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (intArray.full size_p nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) < minimum) ” &&
  “ (oi >= (0 : Int)) ” &&
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= oi) ” &&
  “ (oi < nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - oi)) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (CutScanState nv kv edges minimum oi components parent_data order_data sizes) ”
  &&  (((size_p + ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i size_p (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) (0 : Int) nv sizes)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH7 : (Pre nv kv edges)) (PreH8 : (nn = nv)) (PreH9 : (kk = kv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (((2 * nn) - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * nn) - 2)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH7 : (Pre nv kv edges)) (PreH8 : (nn = nv)) (PreH9 : (kk = kv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((2 * nn) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * nn)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH7 : (Pre nv kv edges)) (PreH8 : (nn = nv)) (PreH9 : (kk = kv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH7 : (Pre nv kv edges)) (PreH8 : (nn = nv)) (PreH9 : (kk = kv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH8 : (Pre nv kv edges)) (PreH9 : (nn = nv)) (PreH10 : (kk = kv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (((2 * nn) - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * nn) - 2)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH8 : (Pre nv kv edges)) (PreH9 : (nn = nv)) (PreH10 : (kk = kv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((2 * nn) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * nn)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH8 : (Pre nv kv edges)) (PreH9 : (nn = nv)) (PreH10 : (kk = kv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH8 : (Pre nv kv edges)) (PreH9 : (nn = nv)) (PreH10 : (kk = kv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (retval_3))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "ec" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ec" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= kv)) (PreH2 : (kv < nv)) (PreH3 : (nv <= 100000)) (PreH4 : (Pre nv kv edges)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (nv - 1))) (PreH7 : (ec = (2 * i))) (PreH8 : (((@Zlength Int) (head_data)) = nv)) (PreH9 : (((@Zlength Int) (to_done)) = ec)) (PreH10 : (((@Zlength Int) (next_done)) = ec)) (PreH11 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH12 : (CurrentEdgeFresh edges i)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= kv)) (PreH2 : (kv < nv)) (PreH3 : (nv <= 100000)) (PreH4 : (Pre nv kv edges)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (nv - 1))) (PreH7 : (ec = (2 * i))) (PreH8 : (((@Zlength Int) (head_data)) = nv)) (PreH9 : (((@Zlength Int) (to_done)) = ec)) (PreH10 : (((@Zlength Int) (next_done)) = ec)) (PreH11 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH12 : (CurrentEdgeFresh edges i)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((ec + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ec + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> ((ec + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (((ec + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((ec + 1) + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> ((ec + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "top" ) )) # Int |->_)
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** ((( &( "top" ) )) # Int |-> (1))
  ** (intArray.mixed_full retval_3 nv cells)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : ((-1) <= parent_v)) (PreH9 : (parent_v < nv)) (PreH10 : (v = (Znth i order_data (0 : Int)))) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : ((-1) <= e)) (PreH13 : (e < ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (head_data)) = nv)) (PreH15 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (order_data)) = top)) (PreH18 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH21 : (Pre nv kv edges)) (PreH22 : (TreeAttachmentCut edges)) (PreH23 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH24 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH25 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : ((-1) <= parent_v)) (PreH9 : (parent_v < nv)) (PreH10 : (v = (Znth i order_data (0 : Int)))) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : ((-1) <= e)) (PreH13 : (e < ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (head_data)) = nv)) (PreH15 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (order_data)) = top)) (PreH18 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH21 : (Pre nv kv edges)) (PreH22 : (TreeAttachmentCut edges)) (PreH23 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH24 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH25 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) ” &&
  “ ((kv + 1) ≠ (0 : Int)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) ” &&
  “ ((kv + 1) ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_38_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) ”

noncomputable def solver_safety_wit_38_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((kv + 1) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
)

noncomputable def solver_safety_wit_39_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((kv + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_39_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((INT_MIN) <= (kv + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> ((Z.quot nv (kv + 1))))
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)

noncomputable def solver_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((lo + hi) <= INT_MAX) ”

noncomputable def solver_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)

noncomputable def solver_safety_wit_45_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_45_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
)

noncomputable def solver_safety_wit_47_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_47_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (retval_3))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  EX head_p : Int, EX to_p : Int, EX next_p : Int, EX head_init : (List Int),
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) (0 : Int) head_init)
  ** (intArray.undef_seg head_p (0 : Int) nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.undef_seg retval (0 : Int) nv)
  ** (intArray.undef_full retval_2 ((2 * nv) - 2))
  ** (intArray.undef_full retval_3 ((2 * nv) - 2))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nn) - 2))
  ** (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.undef_seg retval (0 : Int) nv)
  ** (intArray.undef_full retval_2 ((2 * nv) - 2))
  ** (intArray.undef_full retval_3 ((2 * nv) - 2))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_init_2 : (List Int),
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (head_init_2)) = (i + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q head_init_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p_2 (0 : Int) (i + 1) head_init_2)
  ** (intArray.undef_seg head_p_2 (i + 1) nv)
  ** (intArray.undef_full to_p_2 ((2 * nv) - 2))
  ** (intArray.undef_full next_p_2 ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data : (List Int), EX to_done : (List Int), EX next_done : (List Int),
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nv - 1)) ” &&
  “ ((0 : Int) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_done)) = (0 : Int)) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p_2 nv head_data)
  ** (intArray.seg to_p_2 (0 : Int) (0 : Int) to_done)
  ** (intArray.undef_seg to_p_2 (0 : Int) ((2 * nv) - 2))
  ** (intArray.seg next_p_2 (0 : Int) (0 : Int) next_done)
  ** (intArray.undef_seg next_p_2 (0 : Int) ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (CurrentEdgeFresh edges (0 : Int)) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (CurrentEdgeFresh edges (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data_2 : (List Int), EX to_done_2 : (List Int), EX next_done_2 : (List Int),
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (nv - 1)) ” &&
  “ (((ec + 1) + 1) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (next_done_2)) = ((ec + 1) + 1)) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) head_data_2 to_done_2 next_done_2) ” &&
  “ (CurrentEdgeFresh edges (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.seg to_p_2 (0 : Int) ((ec + 1) + 1) to_done_2)
  ** (intArray.undef_seg to_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p_2 (0 : Int) ((ec + 1) + 1) next_done_2)
  ** (intArray.undef_seg next_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (CurrentEdgeFresh edges (i + 1)) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (CurrentEdgeFresh edges (i + 1))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1))

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1))

noncomputable def solver_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data_2 : (List Int), EX to_data : (List Int), EX next_data : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data next_data) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (AdjacencyModel nv edges head_data to_done next_done) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyModel nv edges head_data to_done next_done)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p : Int, EX order_p : Int, EX size_p : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data : (List Int), EX parent_cells : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = 1) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges (0 : Int) order_data parent_cells) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) 1 order_data)
  ** (intArray.undef_seg order_p 1 nv)
  ** (intArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((-1) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : ((-1) >= INT_MIN)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (FreshSizeCells nv cells)) (PreH7 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH8 : (retval_2 ≠ (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : (1 <= kv)) (PreH12 : (kv < nv)) (PreH13 : (nv <= 100000)) (PreH14 : (Pre nv kv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
|--
  EX order_data : (List Int), EX parent_cells : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = 1) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalEntryState nv edges (0 : Int) order_data parent_cells) ”
  &&  (intArray.mixed_full retval nv parent_cells)
  ** (intArray.seg retval_2 (0 : Int) 1 order_data)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i < top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)), EX parent_v : Int,
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) order_data (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) < nv) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges i order_data_2 parent_cells_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (((parent_p_2 + ((Znth (i - (0 : Int)) order_data (0 : Int)) * sizeof(INT)))) # Int |-> (parent_v))
  ** (intArray.mixed_missing_i parent_p_2 (Znth (i - (0 : Int)) order_data (0 : Int)) (0 : Int) nv parent_cells_2)
  ** (intArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (intArray.undef_seg order_p_2 top nv)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i < top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) order_data (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) < ((@Zlength Int) (head_data))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) = (Znth i order_data (0 : Int))) ” &&
  “ ((-1) <= v1) ” &&
  “ (v1 < ((@Zlength Int) (head_data))) ” &&
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (v1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.full head_p nv head_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth v head_data (0 : Int))) ” &&
  “ ((Znth v head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth v head_data (0 : Int))) ” &&
  “ ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (intArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (intArray.undef_seg order_p_2 top nv)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  TT && emp 
|--
  “ ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth v head_data (0 : Int))) ” &&
  “ ((Znth v head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth v head_data (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top < nv))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth v head_data (0 : Int)))

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((Znth v head_data (0 : Int)) < ((2 * nv) - 2))

noncomputable def solver_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((-1) <= (Znth v head_data (0 : Int)))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "traversal_parent" ) )) # Int |-> (parent_v))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= top) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges (i + 1) order_data_2 parent_cells_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (intArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (intArray.undef_seg order_p_2 top nv)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  TT && emp 
|--
  “ (TraversalEntryState nv edges (i + 1) order_data parent_cells) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (TraversalEntryState nv edges (i + 1) order_data parent_cells)

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (top + 1)) ” &&
  “ (1 <= (top + 1)) ” &&
  “ ((top + 1) <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = (top + 1)) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (top + 1))) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> ((top + 1) < nv)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (intArray.seg order_p_2 (0 : Int) (top + 1) order_data_2)
  ** (intArray.undef_seg order_p_2 (top + 1) nv)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  TT && emp 
|--
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> ((top + 1) < nv)) ” &&
  “ (TraversalAdjState nv edges i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (top + 1))) -> ((((0 : Int) <= (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))) = nv) ” &&
  “ (((@Zlength Int) ((order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))) = (top + 1)) ” &&
  “ ((Znth v ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (parent_v))) ” &&
  “ (v = (Znth i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> ((top + 1) < nv))

noncomputable def solver_entail_wit_11_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (TraversalAdjState nv edges i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) head_data to_data next_data v parent_v (Znth e next_data (0 : Int)))

noncomputable def solver_entail_wit_11_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (top + 1))) -> ((((0 : Int) <= (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))

noncomputable def solver_entail_wit_11_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))) = nv)

noncomputable def solver_entail_wit_11_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (((@Zlength Int) ((order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))) = (top + 1))

noncomputable def solver_entail_wit_11_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((Znth v ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (parent_v)))

noncomputable def solver_entail_wit_11_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (v = (Znth i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (intArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (intArray.undef_seg order_p_2 top nv)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  TT && emp 
|--
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top < nv))

noncomputable def solver_entail_wit_11_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth e next_data (0 : Int)))

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "top" ) )) # Int |-> (top))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data order_data_2) ” &&
  “ (SearchState nv kv edges 1 (Z.quot nv (kv + 1)) 1) ”
  &&  ((( &( "top" ) )) # Int |-> (nv))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full parent_p_2 nv parent_data)
  ** (intArray.full order_p_2 nv order_data_2)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (parent_p : Int) (order_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
|--
  EX parent_data : (List Int), EX order_data_2 : (List Int),
  “ (top = nv) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data_2) ” &&
  “ (SearchState nv kv edges 1 (Z.quot nv (kv + 1)) 1) ”
  &&  (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data_2)
)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges lo hi ans) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full parent_p_2 nv parent_data_2)
  ** (intArray.full order_p_2 nv order_data_2)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  TT && emp 
|--
  “ (ans <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (hi <= nv) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ (1 <= lo) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (ans <= nv)

noncomputable def solver_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (1 <= ans)

noncomputable def solver_entail_wit_13_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (hi <= nv)

noncomputable def solver_entail_wit_13_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  ((0 : Int) <= hi)

noncomputable def solver_entail_wit_13_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (lo <= (nv + 1))

noncomputable def solver_entail_wit_13_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (1 <= lo)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= ((Z.quot (lo + hi) 2) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full parent_p_2 nv parent_data_2)
  ** (intArray.full order_p_2 nv order_data_2)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (nv + 1)) ” &&
  “ (1 <= ((Z.quot (lo + hi) 2) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2))

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((Z.quot (lo + hi) 2) <= nv)

noncomputable def solver_entail_wit_14_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  (1 <= (Z.quot (lo + hi) 2))

noncomputable def solver_entail_wit_14_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  (((Z.quot (lo + hi) 2) + 1) <= (nv + 1))

noncomputable def solver_entail_wit_14_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  (1 <= ((Z.quot (lo + hi) 2) + 1))

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full parent_p_2 nv parent_data_2)
  ** (intArray.full order_p_2 nv order_data_2)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) <= nv) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans)

noncomputable def solver_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  (((Z.quot (lo + hi) 2) - 1) <= nv)

noncomputable def solver_entail_wit_14_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1))

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full parent_p_2 nv parent_data_2)
  ** (intArray.full order_p_2 nv order_data_2)
  ** (intArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
|--
  EX head_after : Int, EX to_after : Int, EX next_after : Int, EX parent_after : Int, EX order_after : Int, EX size_after : Int,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_after))
  ** ((( &( "to" ) )) # Ptr |-> (to_after))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_after))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_after))
  ** ((( &( "order" ) )) # Ptr |-> (order_after))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_after))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
)

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_before : Int) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= kv)) (PreH2 : (kv < nv)) (PreH3 : (nv <= 100000)) (PreH4 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH6 : (Pre nv kv edges)) (PreH7 : (nn = nv)) (PreH8 : (kk = kv)) (PreH9 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (head_before))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((0 : Int) <= nn) ” &&
  “ ((nn * sizeof(INT)) = (nn * sizeof(INT))) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (nn = nv) ” &&
  “ (kk = kv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (head_before))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH7 : (Pre nv kv edges)) (PreH8 : (nn = nv)) (PreH9 : (kk = kv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((0 : Int) <= ((2 * nn) - 2)) ” &&
  “ ((((2 * nn) - 2) * sizeof(INT)) = (((2 * nn) - 2) * sizeof(INT))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (nn = nv) ” &&
  “ (kk = kv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH8 : (Pre nv kv edges)) (PreH9 : (nn = nv)) (PreH10 : (kk = kv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((0 : Int) <= ((2 * nn) - 2)) ” &&
  “ ((((2 * nn) - 2) * sizeof(INT)) = (((2 * nn) - 2) * sizeof(INT))) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (nn = nv) ” &&
  “ (kk = kv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.undef_full retval_2 ((2 * nn) - 2))
  ** (intArray.undef_full retval nn)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_before))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
|--
  “ (i < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = i) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((ev + (i * sizeof(INT)))) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.missing_i ev i (0 : Int) (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((eu + (i * sizeof(INT)))) # Int |-> ((Znth i eu_data (0 : Int))))
  ** (intArray.missing_i eu i (0 : Int) (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((to_p + (ec * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int))))
  ** (intArray.missing_i head_p (Znth i eu_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((next_p + (ec * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.seg next_p (0 : Int) ec next_done)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head_p (Znth i eu_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((to_p + ((ec + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int))))
  ** (intArray.missing_i head_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((next_p + ((ec + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv < nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= kv)) (PreH4 : (kv < nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (((@Zlength Int) (head_data)) = nv)) (PreH9 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= kv)) (PreH5 : (kv < nv)) (PreH6 : (nv <= 100000)) (PreH7 : (Pre nv kv edges)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH11 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval_2 nv)
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (FreshSizeCells nv cells) ” &&
  “ (((@Zlength (Option Int)) (cells)) = nv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg retval_2 1 nv)
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv < nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (FreshSizeCells nv cells) ” &&
  “ (((@Zlength (Option Int)) (cells)) = nv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (((retval + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg retval_2 1 nv)
  ** (intArray.mixed_full retval_3 nv cells)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i < top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (i < top) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= top) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalEntryState nv edges i order_data parent_cells) ”
  &&  (((order_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) order_data (0 : Int))))
  ** (intArray.missing_i order_p i (0 : Int) top order_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (((parent_p + (v * sizeof(INT)))) # Int |-> (parent_v))
  ** (intArray.mixed_missing_i parent_p v (0 : Int) nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalEntryState nv edges i order_data parent_cells) ”
  &&  (((head_p + (v * sizeof(INT)))) # Int |-> ((Znth v head_data (0 : Int))))
  ** (intArray.missing_i head_p v (0 : Int) nv head_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (((parent_p + (v * sizeof(INT)))) # Int |-> (parent_v))
  ** (intArray.mixed_missing_i parent_p v (0 : Int) nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e ≠ (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v < nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((parent_p + ((Znth e to_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i parent_p (Znth e to_data (0 : Int)) (0 : Int) nv parent_cells)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((order_p + (top * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top < nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v < nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e < ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (top < nv) ” &&
  “ (e <= INT_MAX) ” &&
  “ (parent_v <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (ec <= INT_MAX) ” &&
  “ (kv <= INT_MAX) ” &&
  “ (nv <= INT_MAX) ” &&
  “ (e >= INT_MIN) ” &&
  “ (parent_v >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (ec >= INT_MIN) ” &&
  “ (kv >= INT_MIN) ” &&
  “ (nv >= INT_MIN) ” &&
  “ ((Znth e to_data (0 : Int)) ≠ parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int |-> ((Znth e next_data (0 : Int))))
  ** (intArray.missing_i next_p e (0 : Int) ((2 * nv) - 2) next_data)
  ** (intArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg order_p (top + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v < nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v < nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv))) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)
|--
  “ ((Znth e to_data (0 : Int)) = parent_v) ” &&
  “ (e ≠ (-1)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v < nv) ” &&
  “ (v = (Znth i order_data (0 : Int))) ” &&
  “ ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int)) < nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv < nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top < nv)) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int |-> ((Znth e next_data (0 : Int))))
  ** (intArray.missing_i next_p e (0 : Int) ((2 * nv) - 2) next_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.mixed_full parent_p nv parent_cells)
  ** (intArray.seg order_p (0 : Int) top order_data)
  ** (intArray.undef_seg order_p top nv)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_29_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (nv <= 100000) ” &&
  “ (kv < nv) ” &&
  “ (1 <= kv) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ”
)

noncomputable def solver_partial_solve_wit_29_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= (Z.quot (lo + hi) 2)) ”

noncomputable def solver_partial_solve_wit_29_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((Z.quot (lo + hi) 2) <= nv) ”

noncomputable def solver_partial_solve_wit_29_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= kv) ”

noncomputable def solver_partial_solve_wit_29_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (kv < nv) ”

noncomputable def solver_partial_solve_wit_29_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (nv <= 100000) ”

noncomputable def solver_partial_solve_wit_29_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (lo <= hi) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ (SearchState nv kv edges lo hi ans) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_29_pure (programVariables := programVariables) -> solver_partial_solve_wit_29_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full head_p nv head_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_31_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (head_data)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
)

noncomputable def solver_partial_solve_wit_31_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (head_data)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_31_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_31_pure (programVariables := programVariables) -> solver_partial_solve_wit_31_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_32_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (head_data)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
)

noncomputable def solver_partial_solve_wit_32_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (head_data)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_32_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_32_pure (programVariables := programVariables) -> solver_partial_solve_wit_32_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full parent_p nv parent_data)
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full parent_p nv parent_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.full order_p nv order_data)
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.full order_p nv order_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.undef_full size_p nv)

noncomputable def solver_partial_solve_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (intArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi < lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (intArray.undef_full size_p nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_feasible_safety_wit_1 : feasible_safety_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_2 : feasible_safety_wit_2 (programVariables := programVariables)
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
  proof_of_feasible_safety_wit_15 : feasible_safety_wit_15 (programVariables := programVariables)
  proof_of_feasible_safety_wit_16 : feasible_safety_wit_16 (programVariables := programVariables)
  proof_of_feasible_safety_wit_17 : feasible_safety_wit_17 (programVariables := programVariables)
  proof_of_feasible_safety_wit_18 : feasible_safety_wit_18 (programVariables := programVariables)
  proof_of_feasible_safety_wit_19 : feasible_safety_wit_19 (programVariables := programVariables)
  proof_of_feasible_safety_wit_20 : feasible_safety_wit_20 (programVariables := programVariables)
  proof_of_feasible_safety_wit_21 : feasible_safety_wit_21 (programVariables := programVariables)
  proof_of_feasible_safety_wit_22 : feasible_safety_wit_22 (programVariables := programVariables)
  proof_of_feasible_safety_wit_23 : feasible_safety_wit_23 (programVariables := programVariables)
  proof_of_feasible_safety_wit_25 : feasible_safety_wit_25 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_8 : feasible_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_9 : feasible_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_10 : feasible_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_11 : feasible_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_12 : feasible_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_13 : feasible_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_14 : feasible_partial_solve_wit_14 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35 (programVariables := programVariables)
  proof_of_feasible_safety_wit_14 : feasible_safety_wit_14 (programVariables := programVariables)
  proof_of_feasible_safety_wit_24 : feasible_safety_wit_24 (programVariables := programVariables)
  proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2 : feasible_entail_wit_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_3 : feasible_entail_wit_3 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4_1 : feasible_entail_wit_4_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4_2 : feasible_entail_wit_4_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4_3 : feasible_entail_wit_4_3 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4_4 : feasible_entail_wit_4_4 (programVariables := programVariables)
  proof_of_feasible_return_wit_1 : feasible_return_wit_1 (programVariables := programVariables)
  proof_of_feasible_return_wit_2 : feasible_return_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29_pure : solver_partial_solve_wit_29_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31_pure : solver_partial_solve_wit_31_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_32_pure : solver_partial_solve_wit_32_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal
