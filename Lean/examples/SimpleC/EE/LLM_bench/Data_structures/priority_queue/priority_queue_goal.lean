import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program
import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program_spec
import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance priority_queue_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) <= child)) (PreH4 : (child <= n)) (PreH5 : (PushSource written S_before n x)) (PreH6 : (PushLoopState written current n child x)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full heap (n + 1) current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def push_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full heap (n + 1) current)
|--
  “ (((child - 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def push_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full heap (n + 1) current)
|--
  “ ((child - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (child - 1)) ”

noncomputable def push_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full heap (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def push_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full heap (n + 1) current)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def push_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) ,
  (((heap + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_heap heap S_before n)
|--
  EX written : (List Int), EX current : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n n x) ”
  &&  (intArray.full heap (n + 1) current)
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < heap_capacity)) ,
  (((heap + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_heap heap S_before n)
|--
  EX written : (List Int), EX current : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n n x) ”
  &&  (intArray.full heap (n + 1) current)
)

noncomputable def push_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  EX written_2 : (List Int), EX current_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= n) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (PushSource written_2 S_before n x) ” &&
  “ (PushLoopState written_2 current_2 n child x) ”
  &&  (intArray.full heap (n + 1) current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  TT && emp 
|--
  EX written_2 : (List Int),
  “ ((0 : Int) < child) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) <= n) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (PushSource written_2 S_before n x) ” &&
  “ (PushLoopState written_2 current n child x) ”
  &&  emp
)

noncomputable def push_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) ((@replace_Znth Int) (child) ((Znth parent current (0 : Int))) (((@replace_Znth Int) (parent) ((Znth child current (0 : Int))) (current)))))
|--
  EX written_2 : (List Int), EX current_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent <= n) ” &&
  “ (PushSource written_2 S_before n x) ” &&
  “ (PushLoopState written_2 current_2 n parent x) ”
  &&  (intArray.full heap (n + 1) current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  TT && emp 
|--
  EX written_2 : (List Int),
  “ (PushSource written_2 S_before n x) ” &&
  “ (PushLoopState written_2 ((@replace_Znth Int) (child) ((Znth (heap_parent (child)) current (0 : Int))) (((@replace_Znth Int) ((heap_parent (child))) ((Znth child current (0 : Int))) (current)))) n (heap_parent (child)) x) ”
  &&  emp
)

noncomputable def push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))
)

noncomputable def push_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x)) (PreH7 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))

noncomputable def push_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) >= (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) >= (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))
)

noncomputable def push_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) >= (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  (store_heap heap ((@multiset_insert Int) (S_before) (x)) (n + 1))

noncomputable def push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) ,
  (store_heap heap S_before n)
  ** (intArray.undef_seg heap n (n + 1))
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ”
  &&  (((heap + (n * sizeof(INT)))) # Int |->_)
  ** (store_heap heap S_before n)

noncomputable def push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource written S_before n x)) (PreH10 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int |-> ((Znth parent current (0 : Int))))
  ** (intArray.missing_i heap parent (0 : Int) (n + 1) current)

noncomputable def push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child <= n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource written S_before n x)) (PreH10 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (child * sizeof(INT)))) # Int |-> ((Znth child current (0 : Int))))
  ** (intArray.missing_i heap child (0 : Int) (n + 1) current)

noncomputable def push_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  “ ((Znth parent current (0 : Int)) < (Znth child current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int |-> ((Znth parent current (0 : Int))))
  ** (intArray.missing_i heap parent (0 : Int) (n + 1) current)

noncomputable def push_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  “ ((Znth parent current (0 : Int)) < (Znth child current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (child * sizeof(INT)))) # Int |-> ((Znth child current (0 : Int))))
  ** (intArray.missing_i heap child (0 : Int) (n + 1) current)

noncomputable def push_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) current)
|--
  “ ((Znth parent current (0 : Int)) < (Znth child current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i heap parent (0 : Int) (n + 1) current)

noncomputable def push_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (x : Int) (written : (List Int)) (current : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent current (0 : Int)) < (Znth child current (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child <= n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x)) (PreH11 : (PushLoopState written current n child x)) ,
  (intArray.full heap (n + 1) ((@replace_Znth Int) (parent) ((Znth child current (0 : Int))) (current)))
|--
  “ ((Znth parent current (0 : Int)) < (Znth child current (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child <= n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent <= n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (PushSource written S_before n x) ” &&
  “ (PushLoopState written current n child x) ”
  &&  (((heap + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i heap child (0 : Int) (n + 1) ((@replace_Znth Int) (parent) ((Znth child current (0 : Int))) (current)))

noncomputable def build_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full heap n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (input)) = n)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full heap n input)
|--
  “ False ”

noncomputable def build_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap ((@multiset_insert Int) (S_prefix) (x)) (i + 1))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap ((@multiset_insert Int) (S_prefix) (x)) (i + 1))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  (intArray.full heap n input)
|--
  (“ (n = (0 : Int)) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (input)) = n) ”
  &&  (intArray.full heap n input))
  ||
  (EX S_prefix : (multiset Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix input 1) ”
  &&  (store_heap heap S_prefix 1)
  ** (intArray.seg heap 1 n ((@sublist Int) (1) (n) (input))))

noncomputable def build_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
  ** (store_heap heap S_prefix i)
|--
  EX S_prefix_2 : (multiset Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 input i) ”
  &&  (store_heap heap S_prefix_2 i)
  ** (intArray.undef_seg heap i (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
  ** (store_heap heap S_prefix i)
|--
  EX S_prefix_2 : (multiset Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 input i) ”
  &&  (store_heap heap S_prefix_2 i)
  ** (intArray.undef_seg heap i (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
)

noncomputable def build_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap ((@multiset_insert Int) (S_prefix) (x)) (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  EX S_prefix_2 : (multiset Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix_2 input (i + 1)) ”
  &&  (store_heap heap S_prefix_2 (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (n : Int) (S_prefix : (multiset Int)) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  TT && emp 
|--
  EX S_prefix_2 : (multiset Int),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (input))) ” &&
  “ (BuildPrefixState ((@multiset_insert Int) (S_prefix) ((Znth i input (0 : Int)))) input (i + 1)) ”
  &&  emp
)

noncomputable def build_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (input)) = n)) ,
  (intArray.full heap n input)
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)
) ∨
(
forall (input : (List Int)) (heap : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (input)) = n)) ,
  (intArray.full heap n input)
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)
)

noncomputable def build_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Int) (input)) = n)) ,
  (intArray.full heap n input)
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)

noncomputable def build_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap S_prefix i)
  ** (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)
) ∨
(
forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap S_prefix i)
  ** (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)
)

noncomputable def build_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap S_prefix i)
  ** (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
|--
  (store_heap heap ((@list_to_multiset Int) (input)) n)

noncomputable def build_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap S_prefix i)
  ** (intArray.seg heap i n ((@sublist Int) (i) (n) (input)))
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix input i) ”
  &&  (((heap + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int))))
  ** (intArray.missing_i heap i i n ((@sublist Int) (i) (n) (input)))
  ** (store_heap heap S_prefix i)

noncomputable def build_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (S_prefix : (multiset Int)) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i)) ,
  (store_heap heap S_prefix i)
  ** (intArray.undef_seg heap i (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < heap_capacity) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (x = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildPrefixState S_prefix input i) ”
  &&  (store_heap heap S_prefix i)
  ** (intArray.undef_seg heap i (i + 1))
  ** (intArray.seg heap (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))

noncomputable def pop_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n)) (PreH4 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH5 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full heap n before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n)) (PreH4 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH5 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
  ** ((( &( "ret" ) )) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
  ** ((( &( "ret" ) )) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
  ** ((( &( "ret" ) )) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
  ** ((( &( "ret" ) )) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  ((( &( "idx" ) )) # Int |->_)
  ** (intArray.full heap n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before (0 : Int))) (before)))
  ** ((( &( "ret" ) )) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pop_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((idx * 2) + 1)) ”

noncomputable def pop_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ ((idx * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (idx * 2)) ”

noncomputable def pop_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pop_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : ((0 : Int) <= ((idx * 2) + 1))) (PreH11 : (((idx * 2) + 1) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((idx * 2) + 1)) ”

noncomputable def pop_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ ((idx * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (idx * 2)) ”

noncomputable def pop_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pop_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ ((((idx * 2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((idx * 2) + 1) + 1)) ”

noncomputable def pop_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "largest" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "right" ) )) # Int |-> ((((idx * 2) + 1) + 1)))
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pop_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) < (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  ((( &( "largest" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "right" ) )) # Int |-> ((((idx * 2) + 1) + 1)))
  ** ((( &( "left" ) )) # Int |-> (((idx * 2) + 1)))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full heap n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pop_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) ,
  (store_heap heap S_before n)
|--
  EX before : (List Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (intArray.full heap n before)
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) ,
  (store_heap heap S_before n)
|--
  EX before : (List Int),
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (intArray.full heap n before)
)

noncomputable def pop_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before (0 : Int))) (before)))
|--
  EX before_2 : (List Int), EX current : (List Int),
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (Znth (0 : Int) before_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before_2 n) ” &&
  “ (PrefixMaximum before_2 n (Znth (0 : Int) before (0 : Int))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((0 : Int) <= (((0 : Int) * 2) + 1)) ” &&
  “ ((((0 : Int) * 2) + 1) <= INT_MAX) ” &&
  “ (PopLoopState before_2 current n (0 : Int)) ”
  &&  (intArray.full heap n current)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  TT && emp 
|--
  “ (PopLoopState before ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before (0 : Int))) (before)) n (0 : Int)) ”
  &&  emp
)

noncomputable def pop_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (PopLoopState before ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) before (0 : Int))) (before)) n (0 : Int))

noncomputable def pop_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) < (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  EX before_2 : (List Int), EX current_2 : (List Int),
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before_2 (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before_2 n) ” &&
  “ (PrefixMaximum before_2 n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (((idx * 2) + 1) = ((idx * 2) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) = (((idx * 2) + 1) + 1)) ” &&
  “ ((0 : Int) <= (((idx * 2) + 1) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) < (n - 1)) ” &&
  “ (PopSelectedChild current_2 (n - 1) idx (((idx * 2) + 1) + 1)) ” &&
  “ (PopLoopState before_2 current_2 n idx) ”
  &&  (intArray.full heap n current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) < (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1) idx (((idx * 2) + 1) + 1)) ”
  &&  emp
)

noncomputable def pop_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) < (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  (PopSelectedChild current (n - 1) idx (((idx * 2) + 1) + 1))

noncomputable def pop_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((((idx * 2) + 1) + 1) >= (n - 1))) (PreH2 : (((idx * 2) + 1) < (n - 1))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n)) (PreH8 : (PrefixMaximum before n ret)) (PreH9 : (multiset_maximum S_before ret)) (PreH10 : ((0 : Int) <= idx)) (PreH11 : (idx < (n - 1))) (PreH12 : ((0 : Int) <= ((idx * 2) + 1))) (PreH13 : (((idx * 2) + 1) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  EX before_2 : (List Int), EX current_2 : (List Int),
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before_2 (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before_2 n) ” &&
  “ (PrefixMaximum before_2 n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (((idx * 2) + 1) = ((idx * 2) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) = (((idx * 2) + 1) + 1)) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ (PopSelectedChild current_2 (n - 1) idx ((idx * 2) + 1)) ” &&
  “ (PopLoopState before_2 current_2 n idx) ”
  &&  (intArray.full heap n current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((((idx * 2) + 1) + 1) >= (n - 1))) (PreH2 : (((idx * 2) + 1) < (n - 1))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n)) (PreH8 : (PrefixMaximum before n ret)) (PreH9 : (multiset_maximum S_before ret)) (PreH10 : ((0 : Int) <= idx)) (PreH11 : (idx < (n - 1))) (PreH12 : ((0 : Int) <= ((idx * 2) + 1))) (PreH13 : (((idx * 2) + 1) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx)) ,
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1) idx ((idx * 2) + 1)) ”
  &&  emp
)

noncomputable def pop_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((((idx * 2) + 1) + 1) >= (n - 1))) (PreH2 : (((idx * 2) + 1) < (n - 1))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n)) (PreH8 : (PrefixMaximum before n ret)) (PreH9 : (multiset_maximum S_before ret)) (PreH10 : ((0 : Int) <= idx)) (PreH11 : (idx < (n - 1))) (PreH12 : ((0 : Int) <= ((idx * 2) + 1))) (PreH13 : (((idx * 2) + 1) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx)) ,
  (PopSelectedChild current (n - 1) idx ((idx * 2) + 1))

noncomputable def pop_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) >= (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  EX before_2 : (List Int), EX current_2 : (List Int),
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before_2 (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before_2 n) ” &&
  “ (PrefixMaximum before_2 n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (((idx * 2) + 1) = ((idx * 2) + 1)) ” &&
  “ ((((idx * 2) + 1) + 1) = (((idx * 2) + 1) + 1)) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ (PopSelectedChild current_2 (n - 1) idx ((idx * 2) + 1)) ” &&
  “ (PopLoopState before_2 current_2 n idx) ”
  &&  (intArray.full heap n current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) >= (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1) idx ((idx * 2) + 1)) ”
  &&  emp
)

noncomputable def pop_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((Znth ((idx * 2) + 1) current (0 : Int)) >= (Znth (((idx * 2) + 1) + 1) current (0 : Int)))) (PreH2 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH3 : (((idx * 2) + 1) < (n - 1))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n)) (PreH9 : (PrefixMaximum before n ret)) (PreH10 : (multiset_maximum S_before ret)) (PreH11 : ((0 : Int) <= idx)) (PreH12 : (idx < (n - 1))) (PreH13 : ((0 : Int) <= ((idx * 2) + 1))) (PreH14 : (((idx * 2) + 1) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx)) ,
  (PopSelectedChild current (n - 1) idx ((idx * 2) + 1))

noncomputable def pop_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n ((@replace_Znth Int) (largest) ((Znth idx current (0 : Int))) (((@replace_Znth Int) (idx) ((Znth largest current (0 : Int))) (current)))))
|--
  EX before_2 : (List Int), EX current_2 : (List Int),
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before_2 (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before_2 n) ” &&
  “ (PrefixMaximum before_2 n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ ((0 : Int) <= ((largest * 2) + 1)) ” &&
  “ (((largest * 2) + 1) <= INT_MAX) ” &&
  “ (PopLoopState before_2 current_2 n largest) ”
  &&  (intArray.full heap n current_2)
) ∨
(
forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  TT && emp 
|--
  “ (PopLoopState before ((@replace_Znth Int) (largest) ((Znth idx current (0 : Int))) (((@replace_Znth Int) (idx) ((Znth largest current (0 : Int))) (current)))) n largest) ” &&
  “ (((largest * 2) + 1) <= INT_MAX) ”
  &&  emp
)

noncomputable def pop_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (PopLoopState before ((@replace_Znth Int) (largest) ((Znth idx current (0 : Int))) (((@replace_Znth Int) (idx) ((Znth largest current (0 : Int))) (current)))) n largest)

noncomputable def pop_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (((largest * 2) + 1) <= INT_MAX)

noncomputable def pop_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) >= (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ (multiset_maximum S_before ret) ”
  &&  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) >= (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
)

noncomputable def pop_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : (((idx * 2) + 1) >= (n - 1))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : ((0 : Int) <= ((idx * 2) + 1))) (PreH12 : (((idx * 2) + 1) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)

noncomputable def pop_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) >= (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ (multiset_maximum S_before ret) ”
  &&  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) >= (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
)

noncomputable def pop_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) >= (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) (ret)) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)

noncomputable def pop_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (store_heap heap ((@multiset_remove Int) (S_before) ((Znth (0 : Int) before (0 : Int)))) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
) ∨
(
forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) ((Znth (0 : Int) before (0 : Int)))) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)
)

noncomputable def pop_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  (store_heap heap ((@multiset_remove Int) (S_before) ((Znth (0 : Int) before (0 : Int)))) (n - 1))
  ** (intArray.undef_seg heap (n - 1) n)

noncomputable def pop_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n)) (PreH4 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH5 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (((heap + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) before (0 : Int))))
  ** (intArray.missing_i heap (0 : Int) (0 : Int) n before)

noncomputable def pop_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  “ (n ≠ 1) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (((heap + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) before (0 : Int))))
  ** (intArray.missing_i heap (n - 1) (0 : Int) n before)

noncomputable def pop_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n)) (PreH5 : (PrefixMaximum before n (Znth (0 : Int) before (0 : Int)))) (PreH6 : ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth (0 : Int) before (0 : Int)))) ,
  (intArray.full heap n before)
|--
  “ (n ≠ 1) ” &&
  “ (1 <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n (Znth (0 : Int) before (0 : Int))) ” &&
  “ ((Znth (0 : Int) before (0 : Int)) = (multiset_max (S_before))) ” &&
  “ (multiset_maximum S_before (Znth (0 : Int) before (0 : Int))) ”
  &&  (((heap + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i heap (0 : Int) (0 : Int) n before)

noncomputable def pop_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH2 : (((idx * 2) + 1) < (n - 1))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n)) (PreH8 : (PrefixMaximum before n ret)) (PreH9 : (multiset_maximum S_before ret)) (PreH10 : ((0 : Int) <= idx)) (PreH11 : (idx < (n - 1))) (PreH12 : ((0 : Int) <= ((idx * 2) + 1))) (PreH13 : (((idx * 2) + 1) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ ((((idx * 2) + 1) + 1) < (n - 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (((idx * 2) + 1) * sizeof(INT)))) # Int |-> ((Znth ((idx * 2) + 1) current (0 : Int))))
  ** (intArray.missing_i heap ((idx * 2) + 1) (0 : Int) n current)

noncomputable def pop_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) ,
forall (PreH1 : ((((idx * 2) + 1) + 1) < (n - 1))) (PreH2 : (((idx * 2) + 1) < (n - 1))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n)) (PreH8 : (PrefixMaximum before n ret)) (PreH9 : (multiset_maximum S_before ret)) (PreH10 : ((0 : Int) <= idx)) (PreH11 : (idx < (n - 1))) (PreH12 : ((0 : Int) <= ((idx * 2) + 1))) (PreH13 : (((idx * 2) + 1) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ ((((idx * 2) + 1) + 1) < (n - 1)) ” &&
  “ (((idx * 2) + 1) < (n - 1)) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ ((0 : Int) <= ((idx * 2) + 1)) ” &&
  “ (((idx * 2) + 1) <= INT_MAX) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + ((((idx * 2) + 1) + 1) * sizeof(INT)))) # Int |-> ((Znth (((idx * 2) + 1) + 1) current (0 : Int))))
  ** (intArray.missing_i heap (((idx * 2) + 1) + 1) (0 : Int) n current)

noncomputable def pop_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : (left = ((idx * 2) + 1))) (PreH11 : (right = (left + 1))) (PreH12 : ((0 : Int) <= largest)) (PreH13 : (largest < (n - 1))) (PreH14 : (PopSelectedChild current (n - 1) idx largest)) (PreH15 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int |-> ((Znth idx current (0 : Int))))
  ** (intArray.missing_i heap idx (0 : Int) n current)

noncomputable def pop_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n)) (PreH6 : (PrefixMaximum before n ret)) (PreH7 : (multiset_maximum S_before ret)) (PreH8 : ((0 : Int) <= idx)) (PreH9 : (idx < (n - 1))) (PreH10 : (left = ((idx * 2) + 1))) (PreH11 : (right = (left + 1))) (PreH12 : ((0 : Int) <= largest)) (PreH13 : (largest < (n - 1))) (PreH14 : (PopSelectedChild current (n - 1) idx largest)) (PreH15 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int |-> ((Znth largest current (0 : Int))))
  ** (intArray.missing_i heap largest (0 : Int) n current)

noncomputable def pop_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int |-> ((Znth idx current (0 : Int))))
  ** (intArray.missing_i heap idx (0 : Int) n current)

noncomputable def pop_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int |-> ((Znth largest current (0 : Int))))
  ** (intArray.missing_i heap largest (0 : Int) n current)

noncomputable def pop_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n current)
|--
  “ ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i heap idx (0 : Int) n current)

noncomputable def pop_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (S_before : (multiset Int)) (heap : Int) (n : Int) (before : (List Int)) (current : (List Int)) (ret : Int) (idx : Int) (left : Int) (right : Int) (largest : Int) ,
forall (PreH1 : ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int)))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth (0 : Int) before (0 : Int)))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n)) (PreH7 : (PrefixMaximum before n ret)) (PreH8 : (multiset_maximum S_before ret)) (PreH9 : ((0 : Int) <= idx)) (PreH10 : (idx < (n - 1))) (PreH11 : (left = ((idx * 2) + 1))) (PreH12 : (right = (left + 1))) (PreH13 : ((0 : Int) <= largest)) (PreH14 : (largest < (n - 1))) (PreH15 : (PopSelectedChild current (n - 1) idx largest)) (PreH16 : (PopLoopState before current n idx)) ,
  (intArray.full heap n ((@replace_Znth Int) (idx) ((Znth largest current (0 : Int))) (current)))
|--
  “ ((Znth idx current (0 : Int)) < (Znth largest current (0 : Int))) ” &&
  “ (1 < n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (ret = (Znth (0 : Int) before (0 : Int))) ” &&
  “ (ret = (multiset_max (S_before))) ” &&
  “ (heap_representation S_before before n) ” &&
  “ (PrefixMaximum before n ret) ” &&
  “ (multiset_maximum S_before ret) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < (n - 1)) ” &&
  “ (left = ((idx * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= largest) ” &&
  “ (largest < (n - 1)) ” &&
  “ (PopSelectedChild current (n - 1) idx largest) ” &&
  “ (PopLoopState before current n idx) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i heap largest (0 : Int) n ((@replace_Znth Int) (idx) ((Znth largest current (0 : Int))) (current)))

noncomputable def heap_sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (((@multiset_size Int) (active)) = i)) (PreH7 : (((@Zlength Int) (suffix)) = (n - i))) (PreH8 : (HeapSortState input active suffix)) ,
  ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (store_heap heap active i)
  ** (intArray.seg heap i n suffix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def heap_sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.undef_seg heap (i - 1) i)
  ** ((( &( "extracted" ) )) # Int |-> (retval))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap i n suffix)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def heap_sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.undef_seg heap (i - 1) i)
  ** ((( &( "extracted" ) )) # Int |-> (retval))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap i n suffix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def heap_sort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (((heap + ((i - 1) * sizeof(INT)))) # Int |-> (retval))
  ** (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** ((( &( "extracted" ) )) # Int |-> (retval))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap i n suffix)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def heap_sort_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (((heap + ((i - 1) * sizeof(INT)))) # Int |-> (retval))
  ** (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** ((( &( "extracted" ) )) # Int |-> (retval))
  ** ((( &( "heap" ) )) # Ptr |-> (heap))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg heap i n suffix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def heap_sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  (store_heap heap ((@list_to_multiset Int) (input)) n)
|--
  EX active : (multiset Int), EX suffix : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (((@multiset_size Int) (active)) = n) ” &&
  “ (((@Zlength Int) (suffix)) = (n - n)) ” &&
  “ (HeapSortState input active suffix) ”
  &&  (store_heap heap active n)
  ** (intArray.seg heap n n suffix)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  TT && emp 
|--
  EX active : (multiset Int),
  “ (((@Zlength Int) (input)) <= ((@Zlength Int) (input))) ” &&
  “ (((@multiset_size Int) (((@list_to_multiset Int) (input)))) = ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (((@Zlength Int) (input)) - ((@Zlength Int) (input)))) ” &&
  “ (HeapSortState input ((@list_to_multiset Int) (input)) (@List.nil Int)) ”
  &&  emp
)

noncomputable def heap_sort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (((heap + ((i - 1) * sizeof(INT)))) # Int |-> (retval))
  ** (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.seg heap i n suffix)
|--
  EX active_2 : (multiset Int), EX suffix_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@multiset_size Int) (active_2)) = (i - 1)) ” &&
  “ (((@Zlength Int) (suffix_2)) = (n - (i - 1))) ” &&
  “ (HeapSortState input active_2 suffix_2) ”
  &&  (store_heap heap active_2 (i - 1))
  ** (intArray.seg heap (i - 1) n suffix_2)
) ∨
(
forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (multiset_maximum active retval)) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (((@Zlength Int) (input)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@multiset_size Int) (active)) = i)) (PreH11 : (((@Zlength Int) (suffix)) = (n - i))) (PreH12 : (HeapSortState input active suffix)) ,
  (((heap + ((i - 1) * sizeof(INT)))) # Int |-> (retval))
  ** (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.seg heap i n suffix)
|--
  EX active_2 : (multiset Int), EX suffix_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@multiset_size Int) (active_2)) = (i - 1)) ” &&
  “ (((@Zlength Int) (suffix_2)) = (n - (i - 1))) ” &&
  “ (HeapSortState input active_2 suffix_2) ”
  &&  (store_heap heap active_2 (i - 1))
  ** (intArray.seg heap (i - 1) n suffix_2)
)

noncomputable def heap_sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Int) (active)) = i)) (PreH8 : (((@Zlength Int) (suffix)) = (n - i))) (PreH9 : (HeapSortState input active suffix)) ,
  (store_heap heap active i)
  ** (intArray.seg heap i n suffix)
|--
  EX output : (List Int),
  “ (Permutation input output) ” &&
  “ (increasing output) ”
  &&  (intArray.full heap n output)
) ∨
(
forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Int) (active)) = i)) (PreH8 : (((@Zlength Int) (suffix)) = (n - i))) (PreH9 : (HeapSortState input active suffix)) ,
  (store_heap heap active i)
  ** (intArray.seg heap i n suffix)
|--
  EX output : (List Int),
  “ (Permutation input output) ” &&
  “ (increasing output) ”
  &&  (intArray.full heap n output)
)

noncomputable def heap_sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  (intArray.full heap n input)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ”
  &&  (intArray.full heap n input)

noncomputable def heap_sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Int) (active)) = i)) (PreH8 : (((@Zlength Int) (suffix)) = (n - i))) (PreH9 : (HeapSortState input active suffix)) ,
  (store_heap heap active i)
  ** (intArray.seg heap i n suffix)
|--
  “ (1 <= i) ” &&
  “ (i <= heap_capacity) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@multiset_size Int) (active)) = i) ” &&
  “ (((@Zlength Int) (suffix)) = (n - i)) ” &&
  “ (HeapSortState input active suffix) ”
  &&  (store_heap heap active i)
  ** (intArray.seg heap i n suffix)

noncomputable def heap_sort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (heap : Int) (n : Int) (active : (multiset Int)) (suffix : (List Int)) (i : Int) (retval : Int) ,
forall (PreH1 : (multiset_maximum active retval)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Int) (active)) = i)) (PreH9 : (((@Zlength Int) (suffix)) = (n - i))) (PreH10 : (HeapSortState input active suffix)) ,
  (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.undef_seg heap (i - 1) i)
  ** (intArray.seg heap i n suffix)
|--
  “ (multiset_maximum active retval) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= heap_capacity) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@multiset_size Int) (active)) = i) ” &&
  “ (((@Zlength Int) (suffix)) = (n - i)) ” &&
  “ (HeapSortState input active suffix) ”
  &&  (((heap + ((i - 1) * sizeof(INT)))) # Int |->_)
  ** (store_heap heap ((@multiset_remove Int) (active) (retval)) (i - 1))
  ** (intArray.seg heap i n suffix)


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
  proof_of_build_safety_wit_1 : build_safety_wit_1 (programVariables := programVariables)
  proof_of_build_safety_wit_2 : build_safety_wit_2 (programVariables := programVariables)
  proof_of_build_safety_wit_3 : build_safety_wit_3 (programVariables := programVariables)
  proof_of_build_safety_wit_4 : build_safety_wit_4 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2 (programVariables := programVariables)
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
  proof_of_heap_sort_safety_wit_1 : heap_sort_safety_wit_1 (programVariables := programVariables)
  proof_of_heap_sort_safety_wit_2 : heap_sort_safety_wit_2 (programVariables := programVariables)
  proof_of_heap_sort_safety_wit_3 : heap_sort_safety_wit_3 (programVariables := programVariables)
  proof_of_heap_sort_safety_wit_4 : heap_sort_safety_wit_4 (programVariables := programVariables)
  proof_of_heap_sort_safety_wit_5 : heap_sort_safety_wit_5 (programVariables := programVariables)
  proof_of_heap_sort_partial_solve_wit_1 : heap_sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_heap_sort_partial_solve_wit_2 : heap_sort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_heap_sort_partial_solve_wit_3 : heap_sort_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_push_entail_wit_1 : push_entail_wit_1 (programVariables := programVariables)
  proof_of_push_entail_wit_2 : push_entail_wit_2 (programVariables := programVariables)
  proof_of_push_entail_wit_3 : push_entail_wit_3 (programVariables := programVariables)
  proof_of_push_return_wit_1 : push_return_wit_1 (programVariables := programVariables)
  proof_of_push_return_wit_2 : push_return_wit_2 (programVariables := programVariables)
  proof_of_build_entail_wit_1 : build_entail_wit_1 (programVariables := programVariables)
  proof_of_build_entail_wit_2 : build_entail_wit_2 (programVariables := programVariables)
  proof_of_build_entail_wit_3 : build_entail_wit_3 (programVariables := programVariables)
  proof_of_build_return_wit_1 : build_return_wit_1 (programVariables := programVariables)
  proof_of_build_return_wit_2 : build_return_wit_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_1 : pop_entail_wit_1 (programVariables := programVariables)
  proof_of_pop_entail_wit_2 : pop_entail_wit_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_3_1 : pop_entail_wit_3_1 (programVariables := programVariables)
  proof_of_pop_entail_wit_3_2 : pop_entail_wit_3_2 (programVariables := programVariables)
  proof_of_pop_entail_wit_3_3 : pop_entail_wit_3_3 (programVariables := programVariables)
  proof_of_pop_entail_wit_4 : pop_entail_wit_4 (programVariables := programVariables)
  proof_of_pop_return_wit_1 : pop_return_wit_1 (programVariables := programVariables)
  proof_of_pop_return_wit_2 : pop_return_wit_2 (programVariables := programVariables)
  proof_of_pop_return_wit_3 : pop_return_wit_3 (programVariables := programVariables)
  proof_of_heap_sort_entail_wit_1 : heap_sort_entail_wit_1 (programVariables := programVariables)
  proof_of_heap_sort_entail_wit_2 : heap_sort_entail_wit_2 (programVariables := programVariables)
  proof_of_heap_sort_return_wit_1 : heap_sort_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_goal
