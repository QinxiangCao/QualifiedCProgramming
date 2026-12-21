import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program_spec
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance priority_queue_index_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def push_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) <= child)) (PreH4 : (child <= n)) (PreH5 : (PushSource key_written data_written S_before n data_x key_x)) (PreH6 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def push_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ (((child - 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def push_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((child - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (child - 1)) ”

noncomputable def push_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def push_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def push_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) ,
  (store_heap key data S_before n)
|--
  EX key_base : (List Int), EX data_base : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ (heap_representation S_before key_base data_base n) ”
  &&  (intArray.full key n key_base)
  ** (intArray.undef_seg key n (n + 1))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data n (n + 1))
  ** (intArray.undef_seg data (n + 1) heap_capacity)
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) ,
  (store_heap key data S_before n)
|--
  EX key_base : (List Int), EX data_base : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ (heap_representation S_before key_base data_base n) ”
  &&  (intArray.full key n key_base)
  ** (intArray.undef_seg key n (n + 1))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data n (n + 1))
  ** (intArray.undef_seg data (n + 1) heap_capacity)
)

noncomputable def push_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_base : (List Int)) (data_base : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n)) ,
  (intArray.full data (n + 1) (data_base ++ (data_x :: (@List.nil Int))))
  ** (intArray.full key (n + 1) (key_base ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  EX key_written : (List Int), EX data_written : (List Int), EX key_current : (List Int), EX data_current : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n n data_x key_x) ”
  &&  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (data_x : Int) (key_x : Int) (key_base : (List Int)) (data_base : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n)) ,
  TT && emp 
|--
  EX key_written : (List Int), EX data_written : (List Int),
  “ (n <= n) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written (key_base ++ (key_x :: (@List.nil Int))) (data_base ++ (data_x :: (@List.nil Int))) n n data_x key_x) ”
  &&  emp
)

noncomputable def push_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= n) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 n child data_x key_x) ”
  &&  (intArray.full key (n + 1) key_current_2)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current_2)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  TT && emp 
|--
  EX key_written_2 : (List Int), EX data_written_2 : (List Int),
  “ ((0 : Int) < child) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= n) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current data_current n child data_x key_x) ”
  &&  emp
)

noncomputable def push_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_current_2 (0 : Int)) <= (Znth child key_current_2 (0 : Int))) ” &&
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x) ” &&
  “ (PushResult S_before key_current_2 data_current_2 n data_x key_x) ”
  &&  (intArray.full key (n + 1) key_current_2)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current_2)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  TT && emp 
|--
  “ (PushResult S_before key_current data_current n data_x key_x) ”
  &&  emp
)

noncomputable def push_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (PushResult S_before key_current data_current n data_x key_x)

noncomputable def push_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full data (n + 1) ((@replace_Znth Int) (child) ((Znth parent data_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))))
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent <= n) ” &&
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 n parent data_x key_x) ”
  &&  (intArray.full key (n + 1) key_current_2)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current_2)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  TT && emp 
|--
  EX key_written_2 : (List Int), EX data_written_2 : (List Int),
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 ((@replace_Znth Int) (child) ((Znth (heap_parent (child)) key_current (0 : Int))) (((@replace_Znth Int) ((heap_parent (child))) ((Znth child key_current (0 : Int))) (key_current)))) ((@replace_Znth Int) (child) ((Znth (heap_parent (child)) data_current (0 : Int))) (((@replace_Znth Int) ((heap_parent (child))) ((Znth child data_current (0 : Int))) (data_current)))) n (heap_parent (child)) data_x key_x) ”
  &&  emp
)

noncomputable def push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))
)

noncomputable def push_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x)) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))

noncomputable def push_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushResult S_before key_current data_current n data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushResult S_before key_current data_current n data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))
)

noncomputable def push_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushResult S_before key_current data_current n data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  (store_heap key data ((@multiset_insert (Int × Int)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1))

noncomputable def push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (key_base : (List Int)) (data_base : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n)) ,
  (intArray.full key n key_base)
  ** (intArray.undef_seg key n (n + 1))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data n (n + 1))
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ (heap_representation S_before key_base data_base n) ”
  &&  (((key + (n * sizeof(INT)))) # Int |->_)
  ** (intArray.full key n key_base)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data n (n + 1))
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (key_x : Int) (key_base : (List Int)) (data_base : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n)) ,
  (intArray.full key (n + 1) (key_base ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data n (n + 1))
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ (heap_representation S_before key_base data_base n) ”
  &&  (((data + (n * sizeof(INT)))) # Int |->_)
  ** (intArray.full key (n + 1) (key_base ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data n data_base)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource key_written data_written S_before n data_x key_x)) (PreH10 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_current (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource key_written data_written S_before n data_x key_x)) (PreH10 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_current (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_current (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_current (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key parent (0 : Int) (n + 1) key_current)
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) ((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key child (0 : Int) (n + 1) ((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.full data (n + 1) data_current)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |-> ((Znth parent data_current (0 : Int))))
  ** (intArray.missing_i data parent (0 : Int) (n + 1) data_current)
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full data (n + 1) data_current)
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((data + (child * sizeof(INT)))) # Int |-> ((Znth child data_current (0 : Int))))
  ** (intArray.missing_i data child (0 : Int) (n + 1) data_current)
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full data (n + 1) data_current)
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data parent (0 : Int) (n + 1) data_current)
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def push_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_x : Int) (key_x : Int) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x)) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x)) ,
  (intArray.full data (n + 1) ((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource key_written data_written S_before n data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x) ”
  &&  (((data + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data child (0 : Int) (n + 1) ((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))
  ** (intArray.full key (n + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.undef_seg key (n + 1) heap_capacity)
  ** (intArray.undef_seg data (n + 1) heap_capacity)

noncomputable def build_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (key_input)) = n)) (PreH4 : (((@Zlength Int) (data_input)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (key_input)) = n)) (PreH5 : (((@Zlength Int) (data_input)) = n)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ False ”

noncomputable def build_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= child)) (PreH8 : (child <= i)) (PreH9 : (((@Zlength Int) (key_input)) = n)) (PreH10 : (((@Zlength Int) (data_input)) = n)) (PreH11 : (BuildPrefixState S_prefix key_input data_input i)) (PreH12 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH13 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (((child - 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def build_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((child - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (child - 1)) ”

noncomputable def build_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (key_input)) = n)) (PreH4 : (((@Zlength Int) (data_input)) = n)) ,
  (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  (“ (n = (0 : Int)) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ”
  &&  (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity))
  ||
  (EX S_prefix : (multiset (Int × Int)), EX key_prefix : (List Int), EX data_prefix : (List Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input 1) ” &&
  “ (heap_representation S_prefix key_prefix data_prefix 1) ”
  &&  (intArray.full key 1 key_prefix)
  ** (intArray.seg key 1 n ((@sublist Int) (1) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data 1 data_prefix)
  ** (intArray.seg data 1 n ((@sublist Int) (1) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity))

noncomputable def build_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.full key i key_prefix)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written : (List Int), EX data_written : (List Int), EX key_current : (List Int), EX data_current : (List Int),
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) = (Znth i data_input (0 : Int))) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int)) = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix_2 i (Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) (Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int))) ” &&
  “ (PushLoopState key_written data_written key_current data_current i i (Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) (Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int))) ”
  &&  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.full key i key_prefix)
  ** (intArray.full data i data_prefix)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written : (List Int), EX data_written : (List Int), EX key_current : (List Int), EX data_current : (List Int),
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) = (Znth i data_input (0 : Int))) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int)) = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix_2 i (Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) (Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int))) ” &&
  “ (PushLoopState key_written data_written key_current data_current i i (Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int)) (Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int))) ”
  &&  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
)

noncomputable def build_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= i) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 i child data_x key_x) ”
  &&  (intArray.full key (i + 1) key_current_2)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current_2)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int),
  “ ((0 : Int) < child) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= i) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current data_current i child (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ”
  &&  emp
)

noncomputable def build_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_current_2 (0 : Int)) <= (Znth child key_current_2 (0 : Int))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x) ” &&
  “ (PushResult S_prefix_2 key_current_2 data_current_2 i data_x key_x) ”
  &&  (intArray.full key (i + 1) key_current_2)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current_2)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int),
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ” &&
  “ (PushResult S_prefix_2 key_current data_current i (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ”
  &&  emp
)

noncomputable def build_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full data (i + 1) ((@replace_Znth Int) (child) ((Znth parent data_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))))
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int), EX key_current_2 : (List Int), EX data_current_2 : (List Int),
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent <= i) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x) ” &&
  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 i parent data_x key_x) ”
  &&  (intArray.full key (i + 1) key_current_2)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current_2)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_written_2 : (List Int), EX data_written_2 : (List Int),
  “ (BuildPrefixState S_prefix_2 key_input data_input i) ” &&
  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ” &&
  “ (PushLoopState key_written_2 data_written_2 ((@replace_Znth Int) (child) ((Znth (heap_parent (child)) key_current (0 : Int))) (((@replace_Znth Int) ((heap_parent (child))) ((Znth child key_current (0 : Int))) (key_current)))) ((@replace_Znth Int) (child) ((Znth (heap_parent (child)) data_current (0 : Int))) (((@replace_Znth Int) ((heap_parent (child))) ((Znth child data_current (0 : Int))) (data_current)))) i (heap_parent (child)) (Znth i data_input (0 : Int)) (Znth i key_input (0 : Int))) ”
  &&  emp
)

noncomputable def build_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_prefix : (List Int), EX data_prefix : (List Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1)) ” &&
  “ (heap_representation S_prefix_2 key_prefix data_prefix (i + 1)) ”
  &&  (intArray.full key (i + 1) key_prefix)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_prefix)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Int) (key_input)) = n)) (PreH11 : (((@Zlength Int) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i)) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset (Int × Int)),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (key_input))) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1)) ” &&
  “ (heap_representation S_prefix_2 key_current data_current (i + 1)) ”
  &&  emp
)

noncomputable def build_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX S_prefix_2 : (multiset (Int × Int)), EX key_prefix : (List Int), EX data_prefix : (List Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1)) ” &&
  “ (heap_representation S_prefix_2 key_prefix data_prefix (i + 1)) ”
  &&  (intArray.full key (i + 1) key_prefix)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_prefix)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current (0 : Int)) <= (Znth child key_current (0 : Int)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset (Int × Int)),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (key_input))) ” &&
  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1)) ” &&
  “ (heap_representation S_prefix_2 key_current data_current (i + 1)) ”
  &&  emp
)

noncomputable def build_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (key_input)) = n)) (PreH5 : (((@Zlength Int) (data_input)) = n)) ,
  (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (key_input)) = n)) (PreH5 : (((@Zlength Int) (data_input)) = n)) ,
  (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)
)

noncomputable def build_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (key_input)) = n)) (PreH5 : (((@Zlength Int) (data_input)) = n)) ,
  (intArray.full key n key_input)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n data_input)
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)

noncomputable def build_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)
) ∨
(
forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)
)

noncomputable def build_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  (store_heap key data ((@list_to_multiset (Int × Int)) ((pair_list (key_input) (data_input)))) n)

noncomputable def build_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (heap_representation S_prefix key_prefix data_prefix i) ”
  &&  (((data + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) ((@sublist Int) (i) (n) (data_input)) (0 : Int))))
  ** (intArray.missing_i data i i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_prefix : (List Int)) (data_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (key_input)) = n)) (PreH7 : (((@Zlength Int) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i)) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i)) ,
  (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.full key i key_prefix)
  ** (intArray.seg key i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (heap_representation S_prefix key_prefix data_prefix i) ”
  &&  (((key + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) ((@sublist Int) (i) (n) (key_input)) (0 : Int))))
  ** (intArray.missing_i key i i n ((@sublist Int) (i) (n) (key_input)))
  ** (intArray.seg data i n ((@sublist Int) (i) (n) (data_input)))
  ** (intArray.full key i key_prefix)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data i data_prefix)
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : (((@Zlength Int) (key_input)) = n)) (PreH14 : (((@Zlength Int) (data_input)) = n)) (PreH15 : (BuildPrefixState S_prefix key_input data_input i)) (PreH16 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH17 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_current (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : (data_x = (Znth i data_input (0 : Int)))) (PreH2 : (key_x = (Znth i key_input (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) < child)) (PreH8 : (child <= i)) (PreH9 : ((0 : Int) <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : (((@Zlength Int) (key_input)) = n)) (PreH14 : (((@Zlength Int) (data_input)) = n)) (PreH15 : (BuildPrefixState S_prefix key_input data_input i)) (PreH16 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH17 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_current (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_current (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_current (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key parent (0 : Int) (i + 1) key_current)
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) ((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((key + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key child (0 : Int) (i + 1) ((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data (i + 1) data_current)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |-> ((Znth parent data_current (0 : Int))))
  ** (intArray.missing_i data parent (0 : Int) (i + 1) data_current)
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full data (i + 1) data_current)
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((data + (child * sizeof(INT)))) # Int |-> ((Znth child data_current (0 : Int))))
  ** (intArray.missing_i data child (0 : Int) (i + 1) data_current)
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full data (i + 1) data_current)
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data parent (0 : Int) (i + 1) data_current)
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def build_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (key_input : (List Int)) (data_input : (List Int)) (key : Int) (data : Int) (n : Int) (S_prefix : (multiset (Int × Int))) (key_written : (List Int)) (data_written : (List Int)) (key_current : (List Int)) (data_current : (List Int)) (data_x : Int) (i : Int) (key_x : Int) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int)))) (PreH2 : (data_x = (Znth i data_input (0 : Int)))) (PreH3 : (key_x = (Znth i key_input (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) < child)) (PreH9 : (child <= i)) (PreH10 : ((0 : Int) <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Int) (key_input)) = n)) (PreH15 : (((@Zlength Int) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i)) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x)) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x)) ,
  (intArray.full data (i + 1) ((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)
|--
  “ ((Znth parent key_current (0 : Int)) > (Znth child key_current (0 : Int))) ” &&
  “ (data_x = (Znth i data_input (0 : Int))) ” &&
  “ (key_x = (Znth i key_input (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= i) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= i) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (((@Zlength Int) (key_input)) = n) ” &&
  “ (((@Zlength Int) (data_input)) = n) ” &&
  “ (BuildPrefixState S_prefix key_input data_input i) ” &&
  “ (PushSource key_written data_written S_prefix i data_x key_x) ” &&
  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x) ”
  &&  (((data + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data child (0 : Int) (i + 1) ((@replace_Znth Int) (parent) ((Znth child data_current (0 : Int))) (data_current)))
  ** (intArray.full key (i + 1) ((@replace_Znth Int) (child) ((Znth parent key_current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child key_current (0 : Int))) (key_current)))))
  ** (intArray.seg key (i + 1) n ((@sublist Int) ((i + 1)) (n) (key_input)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.seg data (i + 1) n ((@sublist Int) ((i + 1)) (n) (data_input)))
  ** (intArray.undef_seg data n heap_capacity)

noncomputable def pop_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  ((( &( "result_key" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  ((( &( "result_data" ) )) # Int |->_)
  ** (intArray.full key n before_key)
  ** ((( &( "result_key" ) )) # Int |-> ((Znth (0 : Int) before_key (0 : Int))))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (heap_representation S_before before_key before_data n)) (PreH6 : (PrefixMinimum before_key before_data n popped)) (PreH7 : (multiset_minimum S_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  ((( &( "idx" ) )) # Int |->_)
  ** (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_data (0 : Int))) (before_data)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((idx * 2) + 1)) ”

noncomputable def pop_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((idx * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (idx * 2)) ”

noncomputable def pop_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pop_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : ((0 : Int) <= ((idx * 2) + 1))) (PreH8 : (((idx * 2) + 1) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n)) (PreH10 : (PrefixMinimum before_key before_data n popped)) (PreH11 : (multiset_minimum S_before popped)) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((idx * 2) + 1)) ”

noncomputable def pop_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((idx * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (idx * 2)) ”

noncomputable def pop_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pop_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((((idx * 2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((idx * 2) + 1) + 1)) ”

noncomputable def pop_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (n - 1))) (PreH12 : ((0 : Int) <= right)) (PreH13 : (right <= (n - 1))) (PreH14 : (heap_representation S_before before_key before_data n)) (PreH15 : (PrefixMinimum before_key before_data n popped)) (PreH16 : (multiset_minimum S_before popped)) (PreH17 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "smallest" ) )) # Int |-> (smallest))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (n - 1))) (PreH12 : ((0 : Int) <= right)) (PreH13 : (right <= (n - 1))) (PreH14 : (heap_representation S_before before_key before_data n)) (PreH15 : (PrefixMinimum before_key before_data n popped)) (PreH16 : (multiset_minimum S_before popped)) (PreH17 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "smallest" ) )) # Int |-> (smallest))
  ** (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) ,
forall (PreH1 : (1 <= n)) ,
  (store_heap key data S_before n)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key : (List Int), EX before_data : (List Int), EX popped : (Int × Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) ,
  (store_heap key data S_before n)
|--
  EX before_key : (List Int), EX before_data : (List Int), EX popped : (Int × Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
)

noncomputable def pop_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  (intArray.full data n before_data)
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ ((Znth (0 : Int) before_key (0 : Int)) = (item_key (popped_2))) ” &&
  “ ((Znth (0 : Int) before_data (0 : Int)) = (item_data (popped_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (intArray.full key n before_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  TT && emp 
|--
  EX popped_2 : (Int × Int),
  “ ((Znth (0 : Int) before_key (0 : Int)) = (item_key (popped_2))) ” &&
  “ ((Znth (0 : Int) before_data (0 : Int)) = (item_data (popped_2))) ” &&
  “ (PrefixMinimum before_key before_data n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  emp
)

noncomputable def pop_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n)) (PreH7 : (PrefixMinimum before_key before_data n popped)) (PreH8 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX popped_2 : (Int × Int),
  “ (n = 1) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (0 : Int))
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n)) (PreH7 : (PrefixMinimum before_key before_data n popped)) (PreH8 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX popped_2 : (Int × Int),
  “ (n = 1) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (0 : Int))
)

noncomputable def pop_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n)) (PreH7 : (PrefixMinimum before_key before_data n popped)) (PreH8 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((n - 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (intArray.full key n before_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n)) (PreH7 : (PrefixMinimum before_key before_data n popped)) (PreH8 : (multiset_minimum S_before popped)) ,
  TT && emp 
|--
  “ ((n - 1) <= INT_MAX) ”
  &&  emp
)

noncomputable def pop_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n)) (PreH7 : (PrefixMinimum before_key before_data n popped)) (PreH8 : (multiset_minimum S_before popped)) ,
  ((n - 1) <= INT_MAX)

noncomputable def pop_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_data (0 : Int))) (before_data)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key : (List Int), EX current_data : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((0 : Int) <= (((0 : Int) * 2) + 1)) ” &&
  “ ((((0 : Int) * 2) + 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key current_data n (0 : Int)) ”
  &&  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((0 : Int) <= (((0 : Int) * 2) + 1)) ” &&
  “ ((((0 : Int) * 2) + 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)) ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_data (0 : Int))) (before_data)) n (0 : Int)) ”
  &&  emp
)

noncomputable def pop_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (((idx * 2) + 1) = ((idx * 2) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) = (((idx * 2) + 1) + 1)) ” &&
  “ (((idx * 2) + 1) = ((idx * 2) + 1)) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ ((0 : Int) <= (((idx * 2) + 1) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) <= (n - 1)) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ ((0 : Int) <= (((idx * 2) + 1) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) <= (n - 1)) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx) ”
  &&  emp
)

noncomputable def pop_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right current_key (0 : Int)) < (Znth left current_key (0 : Int)))) (PreH2 : (right < (n - 1))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx < (n - 1))) (PreH9 : (left = ((idx * 2) + 1))) (PreH10 : (right = (left + 1))) (PreH11 : (smallest = left)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left < (n - 1))) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right <= (n - 1))) (PreH16 : (heap_representation S_before before_key before_data n)) (PreH17 : (PrefixMinimum before_key before_data n popped)) (PreH18 : (multiset_minimum S_before popped)) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < (n - 1)) ” &&
  “ (PopSelectedChild current_key_2 (n - 1) idx right) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right current_key (0 : Int)) < (Znth left current_key (0 : Int)))) (PreH2 : (right < (n - 1))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx < (n - 1))) (PreH9 : (left = ((idx * 2) + 1))) (PreH10 : (right = (left + 1))) (PreH11 : (smallest = left)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left < (n - 1))) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right <= (n - 1))) (PreH16 : (heap_representation S_before before_key before_data n)) (PreH17 : (PrefixMinimum before_key before_data n popped)) (PreH18 : (multiset_minimum S_before popped)) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ (PopSelectedChild current_key (n - 1) idx (left + 1)) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx) ”
  &&  emp
)

noncomputable def pop_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right >= (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : (smallest = left)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < (n - 1))) (PreH13 : ((0 : Int) <= right)) (PreH14 : (right <= (n - 1))) (PreH15 : (heap_representation S_before before_key before_data n)) (PreH16 : (PrefixMinimum before_key before_data n popped)) (PreH17 : (multiset_minimum S_before popped)) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key_2 (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right >= (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : (smallest = left)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < (n - 1))) (PreH13 : ((0 : Int) <= right)) (PreH14 : (right <= (n - 1))) (PreH15 : (heap_representation S_before before_key before_data n)) (PreH16 : (PrefixMinimum before_key before_data n popped)) (PreH17 : (multiset_minimum S_before popped)) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ (PopSelectedChild current_key (n - 1) idx left) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx) ”
  &&  emp
)

noncomputable def pop_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right current_key (0 : Int)) >= (Znth left current_key (0 : Int)))) (PreH2 : (right < (n - 1))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx < (n - 1))) (PreH9 : (left = ((idx * 2) + 1))) (PreH10 : (right = (left + 1))) (PreH11 : (smallest = left)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left < (n - 1))) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right <= (n - 1))) (PreH16 : (heap_representation S_before before_key before_data n)) (PreH17 : (PrefixMinimum before_key before_data n popped)) (PreH18 : (multiset_minimum S_before popped)) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key_2 (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right current_key (0 : Int)) >= (Znth left current_key (0 : Int)))) (PreH2 : (right < (n - 1))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx < (n - 1))) (PreH9 : (left = ((idx * 2) + 1))) (PreH10 : (right = (left + 1))) (PreH11 : (smallest = left)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left < (n - 1))) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right <= (n - 1))) (PreH16 : (heap_representation S_before before_key before_data n)) (PreH17 : (PrefixMinimum before_key before_data n popped)) (PreH18 : (multiset_minimum S_before popped)) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ (PopSelectedChild current_key (n - 1) idx left) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx) ”
  &&  emp
)

noncomputable def pop_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) <= (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (n - 1)) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right <= (n - 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ ((Znth idx current_key_2 (0 : Int)) <= (Znth smallest current_key_2 (0 : Int))) ” &&
  “ (PopSelectedChild current_key_2 (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopReadyState before_key_2 before_data_2 current_key_2 current_data_2 n popped_2) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) <= (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= (n - 1)) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopReadyState before_key_2 before_data_2 current_key current_data n popped) ”
  &&  emp
)

noncomputable def pop_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full data n ((@replace_Znth Int) (smallest) ((Znth idx current_data (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_data (0 : Int))) (current_data)))))
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int), EX current_key_2 : (List Int), EX current_data_2 : (List Int), EX popped_2 : (Int × Int),
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ ((0 : Int) <= ((smallest * 2) + 1)) ” &&
  “ (((smallest * 2) + 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped_2) ” &&
  “ (multiset_minimum S_before popped_2) ” &&
  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n smallest) ”
  &&  (intArray.full key n current_key_2)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data_2)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (S_before : (multiset (Int × Int))) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  TT && emp 
|--
  EX before_key_2 : (List Int), EX before_data_2 : (List Int),
  “ ((item_data (popped)) = (item_data (popped))) ” &&
  “ ((0 : Int) <= ((smallest * 2) + 1)) ” &&
  “ (((smallest * 2) + 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key_2 before_data_2 n) ” &&
  “ (PrefixMinimum before_key_2 before_data_2 n popped) ” &&
  “ (PopLoopState before_key_2 before_data_2 ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))) ((@replace_Znth Int) (smallest) ((Znth idx current_data (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_data (0 : Int))) (current_data)))) n smallest) ”
  &&  emp
)

noncomputable def pop_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) >= (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped_2 : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped_2))) ” &&
  “ (data_out_v = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) >= (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : ((0 : Int) <= ((idx * 2) + 1))) (PreH9 : (((idx * 2) + 1) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n)) (PreH11 : (PrefixMinimum before_key before_data n popped)) (PreH12 : (multiset_minimum S_before popped)) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX popped_2 : (Int × Int),
  “ (result_data = (item_data (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
)

noncomputable def pop_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (n - 1))) (PreH11 : ((0 : Int) <= right)) (PreH12 : (right <= (n - 1))) (PreH13 : ((0 : Int) <= smallest)) (PreH14 : (smallest < (n - 1))) (PreH15 : ((Znth idx current_key (0 : Int)) <= (Znth smallest current_key (0 : Int)))) (PreH16 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH17 : (heap_representation S_before before_key before_data n)) (PreH18 : (PrefixMinimum before_key before_data n popped)) (PreH19 : (multiset_minimum S_before popped)) (PreH20 : (PopReadyState before_key before_data current_key current_data n popped)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped_2 : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped_2))) ” &&
  “ (data_out_v = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (n - 1))) (PreH11 : ((0 : Int) <= right)) (PreH12 : (right <= (n - 1))) (PreH13 : ((0 : Int) <= smallest)) (PreH14 : (smallest < (n - 1))) (PreH15 : ((Znth idx current_key (0 : Int)) <= (Znth smallest current_key (0 : Int)))) (PreH16 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH17 : (heap_representation S_before before_key before_data n)) (PreH18 : (PrefixMinimum before_key before_data n popped)) (PreH19 : (multiset_minimum S_before popped)) (PreH20 : (PopReadyState before_key before_data current_key current_data n popped)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
|--
  EX popped_2 : (Int × Int),
  “ (result_data = (item_data (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
)

noncomputable def pop_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (multiset_minimum S_before popped)) ,
  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped)) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped_2 : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped_2))) ” &&
  “ (data_out_v = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
) ∨
(
forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (multiset_minimum S_before popped)) ,
  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped)) (0 : Int))
|--
  EX popped_2 : (Int × Int),
  “ (result_data = (item_data (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (multiset_minimum S_before popped_2) ”
  &&  (store_heap key data ((@multiset_remove (Int × Int)) (S_before) (popped_2)) (n - 1))
)

noncomputable def pop_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) before_key (0 : Int))))
  ** (intArray.missing_i key (0 : Int) (0 : Int) n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n)) (PreH4 : (PrefixMinimum before_key before_data n popped)) (PreH5 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((data + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) before_data (0 : Int))))
  ** (intArray.missing_i data (0 : Int) (0 : Int) n before_data)
  ** (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((n - 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((key + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) before_key (0 : Int))))
  ** (intArray.missing_i key (n - 1) (0 : Int) n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((n - 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key (0 : Int) (0 : Int) n before_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n before_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((n - 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((data + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) before_data (0 : Int))))
  ** (intArray.missing_i data (n - 1) (0 : Int) n before_data)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= (n - 1))) (PreH6 : ((n - 1) < n)) (PreH7 : ((n - 1) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n)) (PreH9 : (PrefixMinimum before_key before_data n popped)) (PreH10 : (multiset_minimum S_before popped)) ,
  (intArray.full data n before_data)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((n - 1) <= INT_MAX) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ”
  &&  (((data + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data (0 : Int) (0 : Int) n before_data)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before_key (0 : Int))) (before_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : (smallest = left)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < (n - 1))) (PreH13 : ((0 : Int) <= right)) (PreH14 : (right <= (n - 1))) (PreH15 : (heap_representation S_before before_key before_data n)) (PreH16 : (PrefixMinimum before_key before_data n popped)) (PreH17 : (multiset_minimum S_before popped)) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (right < (n - 1)) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ (smallest = left) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (n - 1)) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right <= (n - 1)) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (right * sizeof(INT)))) # Int |-> ((Znth right current_key (0 : Int))))
  ** (intArray.missing_i key right (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right < (n - 1))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : (smallest = left)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < (n - 1))) (PreH13 : ((0 : Int) <= right)) (PreH14 : (right <= (n - 1))) (PreH15 : (heap_representation S_before before_key before_data n)) (PreH16 : (PrefixMinimum before_key before_data n popped)) (PreH17 : (multiset_minimum S_before popped)) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (right < (n - 1)) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ (smallest = left) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (n - 1)) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right <= (n - 1)) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (left * sizeof(INT)))) # Int |-> ((Znth left current_key (0 : Int))))
  ** (intArray.missing_i key left (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : ((0 : Int) <= smallest)) (PreH10 : (smallest < (n - 1))) (PreH11 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH12 : (heap_representation S_before before_key before_data n)) (PreH13 : (PrefixMinimum before_key before_data n popped)) (PreH14 : (multiset_minimum S_before popped)) (PreH15 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (idx * sizeof(INT)))) # Int |-> ((Znth idx current_key (0 : Int))))
  ** (intArray.missing_i key idx (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : ((0 : Int) <= idx)) (PreH6 : (idx < (n - 1))) (PreH7 : (left = ((idx * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : ((0 : Int) <= smallest)) (PreH10 : (smallest < (n - 1))) (PreH11 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH12 : (heap_representation S_before before_key before_data n)) (PreH13 : (PrefixMinimum before_key before_data n popped)) (PreH14 : (multiset_minimum S_before popped)) (PreH15 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest current_key (0 : Int))))
  ** (intArray.missing_i key smallest (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (idx * sizeof(INT)))) # Int |-> ((Znth idx current_key (0 : Int))))
  ** (intArray.missing_i key idx (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest current_key (0 : Int))))
  ** (intArray.missing_i key smallest (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (idx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key idx (0 : Int) n current_key)
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n ((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key smallest (0 : Int) n ((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.full data n current_data)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((data + (idx * sizeof(INT)))) # Int |-> ((Znth idx current_data (0 : Int))))
  ** (intArray.missing_i data idx (0 : Int) n current_data)
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full data n current_data)
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest current_data (0 : Int))))
  ** (intArray.missing_i data smallest (0 : Int) n current_data)
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full data n current_data)
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((data + (idx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data idx (0 : Int) n current_data)
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pop_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset (Int × Int))) (key : Int) (data : Int) (n : Int) (data_out : Int) (key_out : Int) (before_key : (List Int)) (before_data : (List Int)) (current_key : (List Int)) (current_data : (List Int)) (popped : (Int × Int)) (result_key : Int) (result_data : Int) (idx : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int)))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx < (n - 1))) (PreH8 : (left = ((idx * 2) + 1))) (PreH9 : (right = (left + 1))) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < (n - 1))) (PreH12 : (PopSelectedChild current_key (n - 1) idx smallest)) (PreH13 : (heap_representation S_before before_key before_data n)) (PreH14 : (PrefixMinimum before_key before_data n popped)) (PreH15 : (multiset_minimum S_before popped)) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx)) ,
  (intArray.full data n ((@replace_Znth Int) (idx) ((Znth smallest current_data (0 : Int))) (current_data)))
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((Znth idx current_key (0 : Int)) > (Znth smallest current_key (0 : Int))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < (n - 1)) ” &&
  “ (PopSelectedChild current_key (n - 1) idx smallest) ” &&
  “ (heap_representation S_before before_key before_data n) ” &&
  “ (PrefixMinimum before_key before_data n popped) ” &&
  “ (multiset_minimum S_before popped) ” &&
  “ (PopLoopState before_key before_data current_key current_data n idx) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data smallest (0 : Int) n ((@replace_Znth Int) (idx) ((Znth smallest current_data (0 : Int))) (current_data)))
  ** (intArray.full key n ((@replace_Znth Int) (smallest) ((Znth idx current_key (0 : Int))) (((@replace_Znth Int) (idx) ((Znth smallest current_key (0 : Int))) (current_key)))))
  ** (intArray.undef_seg key n heap_capacity)
  ** (intArray.undef_seg data n heap_capacity)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_push_safety_wit_1 : push_safety_wit_1 (programVariables := programVariables)
  proof_of_push_safety_wit_2 : push_safety_wit_2 (programVariables := programVariables)
  proof_of_push_safety_wit_3 : push_safety_wit_3 (programVariables := programVariables)
  proof_of_push_safety_wit_4 : push_safety_wit_4 (programVariables := programVariables)
  proof_of_push_safety_wit_5 : push_safety_wit_5 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_2 : push_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_3 : push_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_4 : push_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_5 : push_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_6 : push_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_7 : push_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_8 : push_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_9 : push_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_10 : push_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_11 : push_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_12 : push_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_build_safety_wit_1 : build_safety_wit_1 (programVariables := programVariables)
  proof_of_build_safety_wit_2 : build_safety_wit_2 (programVariables := programVariables)
  proof_of_build_safety_wit_3 : build_safety_wit_3 (programVariables := programVariables)
  proof_of_build_safety_wit_4 : build_safety_wit_4 (programVariables := programVariables)
  proof_of_build_safety_wit_5 : build_safety_wit_5 (programVariables := programVariables)
  proof_of_build_safety_wit_6 : build_safety_wit_6 (programVariables := programVariables)
  proof_of_build_safety_wit_7 : build_safety_wit_7 (programVariables := programVariables)
  proof_of_build_safety_wit_8 : build_safety_wit_8 (programVariables := programVariables)
  proof_of_build_safety_wit_9 : build_safety_wit_9 (programVariables := programVariables)
  proof_of_build_safety_wit_10 : build_safety_wit_10 (programVariables := programVariables)
  proof_of_build_safety_wit_11 : build_safety_wit_11 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_7 : build_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_8 : build_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_9 : build_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_10 : build_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_11 : build_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_12 : build_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_pop_safety_wit_1 : pop_safety_wit_1 (programVariables := programVariables)
  proof_of_pop_safety_wit_2 : pop_safety_wit_2 (programVariables := programVariables)
  proof_of_pop_safety_wit_3 : pop_safety_wit_3 (programVariables := programVariables)
  proof_of_pop_safety_wit_4 : pop_safety_wit_4 (programVariables := programVariables)
  proof_of_pop_safety_wit_5 : pop_safety_wit_5 (programVariables := programVariables)
  proof_of_pop_safety_wit_6 : pop_safety_wit_6 (programVariables := programVariables)
  proof_of_pop_safety_wit_7 : pop_safety_wit_7 (programVariables := programVariables)
  proof_of_pop_safety_wit_8 : pop_safety_wit_8 (programVariables := programVariables)
  proof_of_pop_safety_wit_9 : pop_safety_wit_9 (programVariables := programVariables)
  proof_of_pop_safety_wit_10 : pop_safety_wit_10 (programVariables := programVariables)
  proof_of_pop_safety_wit_11 : pop_safety_wit_11 (programVariables := programVariables)
  proof_of_pop_safety_wit_12 : pop_safety_wit_12 (programVariables := programVariables)
  proof_of_pop_safety_wit_13 : pop_safety_wit_13 (programVariables := programVariables)
  proof_of_pop_safety_wit_14 : pop_safety_wit_14 (programVariables := programVariables)
  proof_of_pop_safety_wit_15 : pop_safety_wit_15 (programVariables := programVariables)
  proof_of_pop_safety_wit_16 : pop_safety_wit_16 (programVariables := programVariables)
  proof_of_pop_safety_wit_17 : pop_safety_wit_17 (programVariables := programVariables)
  proof_of_pop_safety_wit_18 : pop_safety_wit_18 (programVariables := programVariables)
  proof_of_pop_safety_wit_19 : pop_safety_wit_19 (programVariables := programVariables)
  proof_of_pop_safety_wit_20 : pop_safety_wit_20 (programVariables := programVariables)
  proof_of_pop_safety_wit_21 : pop_safety_wit_21 (programVariables := programVariables)
  proof_of_pop_safety_wit_22 : pop_safety_wit_22 (programVariables := programVariables)
  proof_of_pop_safety_wit_23 : pop_safety_wit_23 (programVariables := programVariables)
  proof_of_pop_safety_wit_24 : pop_safety_wit_24 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_3 : pop_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_4 : pop_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_5 : pop_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_6 : pop_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_7 : pop_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_8 : pop_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_9 : pop_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_10 : pop_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_11 : pop_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_12 : pop_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_13 : pop_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_14 : pop_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_15 : pop_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_16 : pop_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_17 : pop_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_18 : pop_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_push_entail_wit_1 : push_entail_wit_1 (programVariables := programVariables)
  proof_of_push_entail_wit_2 : push_entail_wit_2 (programVariables := programVariables)
  proof_of_push_entail_wit_3 : push_entail_wit_3 (programVariables := programVariables)
  proof_of_push_entail_wit_4 : push_entail_wit_4 (programVariables := programVariables)
  proof_of_push_entail_wit_5 : push_entail_wit_5 (programVariables := programVariables)
  proof_of_push_return_wit_1 : push_return_wit_1 (programVariables := programVariables)
  proof_of_push_return_wit_2 : push_return_wit_2 (programVariables := programVariables)
  proof_of_build_entail_wit_1 : build_entail_wit_1 (programVariables := programVariables)
  proof_of_build_entail_wit_2 : build_entail_wit_2 (programVariables := programVariables)
  proof_of_build_entail_wit_3 : build_entail_wit_3 (programVariables := programVariables)
  proof_of_build_entail_wit_4 : build_entail_wit_4 (programVariables := programVariables)
  proof_of_build_entail_wit_5 : build_entail_wit_5 (programVariables := programVariables)
  proof_of_build_entail_wit_6_1 : build_entail_wit_6_1 (programVariables := programVariables)
  proof_of_build_entail_wit_6_2 : build_entail_wit_6_2 (programVariables := programVariables)
  proof_of_build_return_wit_1 : build_return_wit_1 (programVariables := programVariables)
  proof_of_build_return_wit_2 : build_return_wit_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_1 : pop_entail_wit_1 (programVariables := programVariables)
  proof_of_pop_entail_wit_2 : pop_entail_wit_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_3 : pop_entail_wit_3 (programVariables := programVariables)
  proof_of_pop_entail_wit_4 : pop_entail_wit_4 (programVariables := programVariables)
  proof_of_pop_entail_wit_5 : pop_entail_wit_5 (programVariables := programVariables)
  proof_of_pop_entail_wit_6 : pop_entail_wit_6 (programVariables := programVariables)
  proof_of_pop_entail_wit_7_1 : pop_entail_wit_7_1 (programVariables := programVariables)
  proof_of_pop_entail_wit_7_2 : pop_entail_wit_7_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_7_3 : pop_entail_wit_7_3 (programVariables := programVariables)
  proof_of_pop_entail_wit_8 : pop_entail_wit_8 (programVariables := programVariables)
  proof_of_pop_entail_wit_9 : pop_entail_wit_9 (programVariables := programVariables)
  proof_of_pop_return_wit_1 : pop_return_wit_1 (programVariables := programVariables)
  proof_of_pop_return_wit_2 : pop_return_wit_2 (programVariables := programVariables)
  proof_of_pop_return_wit_3 : pop_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_goal
