import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program_spec
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance priority_queue_decrease_key_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def pqdk_sift_up_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= child)) (PreH4 : (child < n)) (PreH5 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_sift_up_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (((child - 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def pqdk_sift_up_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((child - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (child - 1)) ”

noncomputable def pqdk_sift_up_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_sift_up_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((( &( "parent" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "child" ) )) # Int |-> (child))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pqdk_sift_up_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) ,
  (store_sift_up key data pos data_bound capacity M n idx)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n idx) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) ,
  (store_sift_up key data pos data_bound capacity M n idx)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n idx) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_sift_up_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((Z.quot (child - 1) 2) < n) ” &&
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n child) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  TT && emp 
|--
  “ ((Z.quot (child - 1) 2) = (heap_parent (child))) ” &&
  “ ((Z.quot (child - 1) 2) < n) ” &&
  “ ((Z.quot (child - 1) 2) < child) ” &&
  “ ((0 : Int) <= (Z.quot (child - 1) 2)) ”
  &&  emp
)

noncomputable def pqdk_sift_up_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((Z.quot (child - 1) 2) = (heap_parent (child)))

noncomputable def pqdk_sift_up_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((Z.quot (child - 1) 2) < n)

noncomputable def pqdk_sift_up_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((Z.quot (child - 1) 2) < child)

noncomputable def pqdk_sift_up_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child > (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((0 : Int) <= (Z.quot (child - 1) 2))

noncomputable def pqdk_sift_up_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values_2 (0 : Int)) > (Znth child key_values_2 (0 : Int))) ” &&
  “ ((Znth parent key_values (0 : Int)) = (Znth parent key_values_2 (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) = (Znth parent data_values_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values_2 (0 : Int))) ” &&
  “ ((Znth parent data_values_2 (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values_2 (0 : Int))) ” &&
  “ ((Znth child data_values_2 (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n child) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  TT && emp 
|--
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ”
  &&  emp
)

noncomputable def pqdk_sift_up_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((Znth child data_values (0 : Int)) < data_bound)

noncomputable def pqdk_sift_up_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((0 : Int) <= (Znth child data_values (0 : Int)))

noncomputable def pqdk_sift_up_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((Znth parent data_values (0 : Int)) < data_bound)

noncomputable def pqdk_sift_up_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  ((0 : Int) <= (Znth parent data_values (0 : Int)))

noncomputable def pqdk_sift_up_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n ((@replace_Znth Int) (child) (tmp_data) (((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))))
  ** (intArray.full key n ((@replace_Znth Int) (child) (tmp_key) (((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < n) ” &&
  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n parent) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  TT && emp 
|--
  “ (SiftUpState M ((@replace_Znth Int) (child) (tmp_key) (((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))) ((@replace_Znth Int) (child) (tmp_data) (((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))) ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) (tmp_data) (child) (pos_values)))) data_bound n parent) ”
  &&  emp
)

noncomputable def pqdk_sift_up_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (SiftUpState M ((@replace_Znth Int) (child) (tmp_key) (((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))) ((@replace_Znth Int) (child) (tmp_data) (((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))) ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) (tmp_data) (child) (pos_values)))) data_bound n parent)

noncomputable def pqdk_sift_up_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
)

noncomputable def pqdk_sift_up_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) ,
forall (PreH1 : (child <= (0 : Int))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)

noncomputable def pqdk_sift_up_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) <= (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) <= (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
)

noncomputable def pqdk_sift_up_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) <= (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)

noncomputable def pqdk_sift_up_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_values (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_up_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_values (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_up_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |-> ((Znth parent key_values (0 : Int))))
  ** (intArray.missing_i key parent (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_up_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) ,
forall (PreH1 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) < child)) (PreH5 : (child < n)) (PreH6 : ((0 : Int) <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |-> ((Znth parent data_values (0 : Int))))
  ** (intArray.missing_i data parent (0 : Int) n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_up_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |-> ((Znth parent data_values (0 : Int))))
  ** (intArray.missing_i data parent (0 : Int) n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_up_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((pos + ((Znth parent data_values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos (Znth parent data_values (0 : Int)) (0 : Int) data_bound pos_values)
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (child * sizeof(INT)))) # Int |-> ((Znth child data_values (0 : Int))))
  ** (intArray.missing_i data child (0 : Int) n data_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n data_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((pos + ((Znth child data_values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos (Znth child data_values (0 : Int)) (0 : Int) data_bound ((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child key_values (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key parent (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (child * sizeof(INT)))) # Int |-> ((Znth child data_values (0 : Int))))
  ** (intArray.missing_i data child (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (parent * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data parent (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full data n ((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((key + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key child (0 : Int) n ((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))
  ** (intArray.full data n ((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_up_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (child : Int) (parent : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) < child)) (PreH4 : (child < n)) (PreH5 : ((0 : Int) <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int)))) (PreH10 : (tmp_key = (Znth parent key_values (0 : Int)))) (PreH11 : (tmp_data = (Znth parent data_values (0 : Int)))) (PreH12 : ((0 : Int) <= (Znth parent data_values (0 : Int)))) (PreH13 : ((Znth parent data_values (0 : Int)) < data_bound)) (PreH14 : ((0 : Int) <= (Znth child data_values (0 : Int)))) (PreH15 : ((Znth child data_values (0 : Int)) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child)) ,
  (intArray.full key n ((@replace_Znth Int) (child) (tmp_key) (((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))))
  ** (intArray.full data n ((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) < child) ” &&
  “ (child < n) ” &&
  “ ((0 : Int) <= parent) ” &&
  “ (parent < child) ” &&
  “ (parent < n) ” &&
  “ (parent = (heap_parent (child))) ” &&
  “ ((Znth parent key_values (0 : Int)) > (Znth child key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth parent key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth parent data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth parent data_values (0 : Int))) ” &&
  “ ((Znth parent data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth child data_values (0 : Int))) ” &&
  “ ((Znth child data_values (0 : Int)) < data_bound) ” &&
  “ (SiftUpState M key_values data_values pos_values data_bound n child) ”
  &&  (((data + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data child (0 : Int) n ((@replace_Znth Int) (parent) ((Znth child data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) (child) (tmp_key) (((@replace_Znth Int) (parent) ((Znth child key_values (0 : Int))) (key_values)))))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth child data_values (0 : Int))) (parent) (((@replace_Znth Int) ((Znth parent data_values (0 : Int))) (child) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (((current * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((current * 2) + 1)) ”
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (((current * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((current * 2) + 1)) ”
)

noncomputable def pqdk_sift_down_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (((current * 2) + 1) <= INT_MAX) ”

noncomputable def pqdk_sift_down_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((INT_MIN) <= ((current * 2) + 1)) ”

noncomputable def pqdk_sift_down_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((current * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (current * 2)) ”
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((current * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (current * 2)) ”
)

noncomputable def pqdk_sift_down_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((current * 2) <= INT_MAX) ”

noncomputable def pqdk_sift_down_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((INT_MIN) <= (current * 2)) ”

noncomputable def pqdk_sift_down_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pqdk_sift_down_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_sift_down_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (((current * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((current * 2) + 1)) ”

noncomputable def pqdk_sift_down_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((current * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (current * 2)) ”

noncomputable def pqdk_sift_down_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pqdk_sift_down_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_sift_down_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((current * 2) + 1)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((((current * 2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((current * 2) + 1) + 1)) ”

noncomputable def pqdk_sift_down_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> (((current * 2) + 1)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_sift_down_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) ,
  (store_sift_down key data pos data_bound capacity M n idx)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n idx) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) ,
  (store_sift_down key data pos data_bound capacity M n idx)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n idx) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_sift_down_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (((current * 2) + 1) = ((current * 2) + 1)) ” &&
  “ ((((current * 2) + 1) + 1) = (((current * 2) + 1) + 1)) ” &&
  “ (((current * 2) + 1) = ((current * 2) + 1)) ” &&
  “ ((0 : Int) <= ((current * 2) + 1)) ” &&
  “ (((current * 2) + 1) < n) ” &&
  “ ((0 : Int) <= (((current * 2) + 1) + 1)) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)

noncomputable def pqdk_sift_down_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) < (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < n) ” &&
  “ (SelectedChild key_values_2 n current right) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) < (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  TT && emp 
|--
  “ (SelectedChild key_values n current (left + 1)) ”
  &&  emp
)

noncomputable def pqdk_sift_down_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) < (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (SelectedChild key_values n current (left + 1))

noncomputable def pqdk_sift_down_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : (smallest = left)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < n)) (PreH11 : ((0 : Int) <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values_2 n current smallest) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : (smallest = left)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < n)) (PreH11 : ((0 : Int) <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  TT && emp 
|--
  “ (SelectedChild key_values n current left) ”
  &&  emp
)

noncomputable def pqdk_sift_down_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : (smallest = left)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < n)) (PreH11 : ((0 : Int) <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (SelectedChild key_values n current left)

noncomputable def pqdk_sift_down_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) >= (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values_2 n current smallest) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) >= (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  TT && emp 
|--
  “ (SelectedChild key_values n current left) ”
  &&  emp
)

noncomputable def pqdk_sift_down_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth right key_values (0 : Int)) >= (Znth left key_values (0 : Int)))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2) + 1))) (PreH8 : (right = (left + 1))) (PreH9 : (smallest = left)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < n)) (PreH12 : ((0 : Int) <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (SelectedChild key_values n current left)

noncomputable def pqdk_sift_down_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values_2 (0 : Int)) > (Znth smallest key_values_2 (0 : Int))) ” &&
  “ ((Znth current key_values (0 : Int)) = (Znth current key_values_2 (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) = (Znth current data_values_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values_2 (0 : Int))) ” &&
  “ ((Znth current data_values_2 (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values_2 (0 : Int))) ” &&
  “ ((Znth smallest data_values_2 (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values_2 n current smallest) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  TT && emp 
|--
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ (current < smallest) ” &&
  “ (((current * 2) + 1) < n) ”
  &&  emp
)

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((Znth smallest data_values (0 : Int)) < data_bound)

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((0 : Int) <= (Znth smallest data_values (0 : Int)))

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((Znth current data_values (0 : Int)) < data_bound)

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  ((0 : Int) <= (Znth current data_values (0 : Int)))

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (current < smallest)

noncomputable def pqdk_sift_down_entail_wit_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (((current * 2) + 1) < n)

noncomputable def pqdk_sift_down_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n ((@replace_Znth Int) (smallest) (tmp_data) (((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))))
  ** (intArray.full key n ((@replace_Znth Int) (smallest) (tmp_key) (((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n smallest) ”
  &&  (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  TT && emp 
|--
  “ (SiftDownState M ((@replace_Znth Int) (smallest) (tmp_key) (((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))) ((@replace_Znth Int) (smallest) (tmp_data) (((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))) ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) (tmp_data) (smallest) (pos_values)))) data_bound n smallest) ”
  &&  emp
)

noncomputable def pqdk_sift_down_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (SiftDownState M ((@replace_Znth Int) (smallest) (tmp_key) (((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))) ((@replace_Znth Int) (smallest) (tmp_data) (((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))) ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) (tmp_data) (smallest) (pos_values)))) data_bound n smallest)

noncomputable def pqdk_sift_down_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
)

noncomputable def pqdk_sift_down_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) ,
forall (PreH1 : (((current * 2) + 1) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)

noncomputable def pqdk_sift_down_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) <= (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
) ∨
(
forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) <= (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)
)

noncomputable def pqdk_sift_down_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) <= (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_heap key data pos data_bound capacity M n)

noncomputable def pqdk_sift_down_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : (smallest = left)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < n)) (PreH11 : ((0 : Int) <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (right < n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ (smallest = left) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (right * sizeof(INT)))) # Int |-> ((Znth right key_values (0 : Int))))
  ** (intArray.missing_i key right (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (right < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : (smallest = left)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < n)) (PreH11 : ((0 : Int) <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (right < n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ (smallest = left) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (left * sizeof(INT)))) # Int |-> ((Znth left key_values (0 : Int))))
  ** (intArray.missing_i key left (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= smallest)) (PreH8 : (smallest < n)) (PreH9 : (SelectedChild key_values n current smallest)) (PreH10 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (current * sizeof(INT)))) # Int |-> ((Znth current key_values (0 : Int))))
  ** (intArray.missing_i key current (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= smallest)) (PreH8 : (smallest < n)) (PreH9 : (SelectedChild key_values n current smallest)) (PreH10 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest key_values (0 : Int))))
  ** (intArray.missing_i key smallest (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (current * sizeof(INT)))) # Int |-> ((Znth current key_values (0 : Int))))
  ** (intArray.missing_i key current (0 : Int) n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) ,
forall (PreH1 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2) + 1))) (PreH7 : (right = (left + 1))) (PreH8 : ((0 : Int) <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest)) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (current * sizeof(INT)))) # Int |-> ((Znth current data_values (0 : Int))))
  ** (intArray.missing_i data current (0 : Int) n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (current * sizeof(INT)))) # Int |-> ((Znth current data_values (0 : Int))))
  ** (intArray.missing_i data current (0 : Int) n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_sift_down_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((pos + ((Znth current data_values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos (Znth current data_values (0 : Int)) (0 : Int) data_bound pos_values)
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest data_values (0 : Int))))
  ** (intArray.missing_i data smallest (0 : Int) n data_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n data_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((pos + ((Znth smallest data_values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos (Znth smallest data_values (0 : Int)) (0 : Int) data_bound ((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest key_values (0 : Int))))
  ** (intArray.missing_i key smallest (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (current * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key current (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int |-> ((Znth smallest data_values (0 : Int))))
  ** (intArray.missing_i data smallest (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (current * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data current (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full data n ((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key smallest (0 : Int) n ((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))
  ** (intArray.full data n ((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_sift_down_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M : partial_map) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (n : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (current : Int) (left : Int) (right : Int) (smallest : Int) (tmp_key : Int) (tmp_data : Int) ,
forall (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : ((0 : Int) <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2) + 1))) (PreH6 : (right = (left + 1))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < n)) (PreH9 : ((0 : Int) <= right)) (PreH10 : ((0 : Int) <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int)))) (PreH14 : (tmp_key = (Znth current key_values (0 : Int)))) (PreH15 : (tmp_data = (Znth current data_values (0 : Int)))) (PreH16 : ((0 : Int) <= (Znth current data_values (0 : Int)))) (PreH17 : ((Znth current data_values (0 : Int)) < data_bound)) (PreH18 : ((0 : Int) <= (Znth smallest data_values (0 : Int)))) (PreH19 : ((Znth smallest data_values (0 : Int)) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest)) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current)) ,
  (intArray.full key n ((@replace_Znth Int) (smallest) (tmp_key) (((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))))
  ** (intArray.full data n ((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= current) ” &&
  “ (current < n) ” &&
  “ (left = ((current * 2) + 1)) ” &&
  “ (right = (left + 1)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < n) ” &&
  “ ((0 : Int) <= right) ” &&
  “ ((0 : Int) <= smallest) ” &&
  “ (smallest < n) ” &&
  “ (current < smallest) ” &&
  “ ((Znth current key_values (0 : Int)) > (Znth smallest key_values (0 : Int))) ” &&
  “ (tmp_key = (Znth current key_values (0 : Int))) ” &&
  “ (tmp_data = (Znth current data_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth current data_values (0 : Int))) ” &&
  “ ((Znth current data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth smallest data_values (0 : Int))) ” &&
  “ ((Znth smallest data_values (0 : Int)) < data_bound) ” &&
  “ (SelectedChild key_values n current smallest) ” &&
  “ (SiftDownState M key_values data_values pos_values data_bound n current) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data smallest (0 : Int) n ((@replace_Znth Int) (current) ((Znth smallest data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) (smallest) (tmp_key) (((@replace_Znth Int) (current) ((Znth smallest key_values (0 : Int))) (key_values)))))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth smallest data_values (0 : Int))) (current) (((@replace_Znth Int) ((Znth current data_values (0 : Int))) (smallest) (pos_values)))))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_push_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> (n))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> (n))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”
)

noncomputable def pqdk_push_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> (n))
|--
  “ ((n + 1) <= INT_MAX) ”

noncomputable def pqdk_push_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> (n))
|--
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def pqdk_push_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_push_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> ((n + 1)))
  ** (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def pqdk_push_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((size) # Int |-> ((n + 1)))
  ** (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_push_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_push_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> ((n + 1)))
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ”
  &&  ((size) # Int |-> ((n + 1)))
  ** (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
|--
  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
)

noncomputable def pqdk_push_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (data_x) (n) (pos_values)))
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
|--
  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)

noncomputable def pqdk_push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))
  ** ((size) # Int |-> ((n + 1)))
|--
  ((size) # Int |-> ((n + 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))

noncomputable def pqdk_push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((key + (n * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> (n))
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((data + (n * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> (n))
  ** (intArray.full data n data_values)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> (n))
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos data_x (0 : Int) data_bound pos_values)
  ** (intArray.full data (n + 1) (data_values ++ (data_x :: (@List.nil Int))))
  ** (intArray.undef_seg data (n + 1) capacity)
  ** (intArray.full key (n + 1) (key_values ++ (key_x :: (@List.nil Int))))
  ** (intArray.undef_seg key (n + 1) capacity)
  ** ((size) # Int |-> (n))

noncomputable def pqdk_push_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  ((size) # Int |-> ((n + 1)))
  ** (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < (n + 1)) ” &&
  “ ((n + 1) <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ”
  &&  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1) n)
  ** ((size) # Int |-> ((n + 1)))

noncomputable def pqdk_decrease_key_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_decrease_key_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= (Znth data_x pos_values (0 : Int))) ” &&
  “ ((Znth data_x pos_values (0 : Int)) < n) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ (heap_index_of M_before data_values_2 pos_values_2 data_x (Znth data_x pos_values (0 : Int))) ” &&
  “ (heap_representation M_before key_values_2 data_values_2 pos_values_2 data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  TT && emp 
|--
  “ (heap_index_of M_before data_values pos_values data_x (Znth data_x pos_values (0 : Int))) ” &&
  “ ((Znth data_x pos_values (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth data_x pos_values (0 : Int))) ”
  &&  emp
)

noncomputable def pqdk_decrease_key_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (heap_index_of M_before data_values pos_values data_x (Znth data_x pos_values (0 : Int)))

noncomputable def pqdk_decrease_key_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((Znth data_x pos_values (0 : Int)) < n)

noncomputable def pqdk_decrease_key_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((0 : Int) <= (Znth data_x pos_values (0 : Int)))

noncomputable def pqdk_decrease_key_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full key n ((@replace_Znth Int) (idx) (key_x) (key_values)))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ”
  &&  ((size) # Int |-> (n))
  ** (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full key n ((@replace_Znth Int) (idx) (key_x) (key_values)))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx)
)

noncomputable def pqdk_decrease_key_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full key n ((@replace_Znth Int) (idx) (key_x) (key_values)))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx)

noncomputable def pqdk_decrease_key_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) ,
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)
  ** ((size) # Int |-> (n))
|--
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)

noncomputable def pqdk_decrease_key_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int |-> ((Znth data_x pos_values (0 : Int))))
  ** (intArray.missing_i pos data_x (0 : Int) data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_decrease_key_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ (heap_index_of M_before data_values pos_values data_x idx) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((key + (idx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key idx (0 : Int) n key_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)

noncomputable def pqdk_decrease_key_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (idx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= idx)) (PreH5 : (idx < n)) ,
  ((size) # Int |-> (n))
  ** (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx)
|--
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx < n) ”
  &&  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx)
  ** ((size) # Int |-> (n))

noncomputable def pqdk_update_or_push_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** ((( &( "idx" ) )) # Int |-> ((Znth data_x pos_values (0 : Int))))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_x" ) )) # Int |-> (data_x))
  ** ((( &( "key_x" ) )) # Int |-> (key_x))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_update_or_push_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_update_or_add_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x)) ,
  (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_update_or_add_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_update_or_push_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ (partial_map_absent M_before data_x) ”
  &&  (store_heap key data pos data_bound capacity M_before n)
)

noncomputable def pqdk_update_or_push_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ (partial_map_absent M_before data_x) ”

noncomputable def pqdk_update_or_push_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  (store_heap key data pos data_bound capacity M_before n)

noncomputable def pqdk_update_or_push_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ (partial_map_decrease_key_pre M_before data_x key_x) ”
  &&  (store_heap key data pos data_bound capacity M_before n)
)

noncomputable def pqdk_update_or_push_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  “ (partial_map_decrease_key_pre M_before data_x key_x) ”

noncomputable def pqdk_update_or_push_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((Znth data_x pos_values (0 : Int)) >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : ((0 : Int) <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound pos_values)
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  (store_heap key data pos data_bound capacity M_before n)

noncomputable def pqdk_update_or_push_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  ((size) # Int |-> ((n + 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))
|--
  EX n_after : Int,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x) ”
  &&  ((size) # Int |-> (n_after))
  ** (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))
|--
  “ (partial_map_update_or_add_size M_before n (n + 1) data_x key_x) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) (n + 1))
)

noncomputable def pqdk_update_or_push_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))
|--
  “ (partial_map_update_or_add_size M_before n (n + 1) data_x key_x) ”

noncomputable def pqdk_update_or_push_entail_wit_4_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1))
|--
  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) (n + 1))

noncomputable def pqdk_update_or_push_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)
|--
  EX n_after : Int,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x) ”
  &&  ((size) # Int |-> (n_after))
  ** (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)
|--
  “ (partial_map_update_or_add_size M_before n n data_x key_x) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n)
)

noncomputable def pqdk_update_or_push_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)
|--
  “ (partial_map_update_or_add_size M_before n n data_x key_x) ”

noncomputable def pqdk_update_or_push_entail_wit_4_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n)
|--
  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n)

noncomputable def pqdk_update_or_push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (n_after : Int) ,
forall (PreH1 : (partial_map_update_or_add_size M_before n n_after data_x key_x)) ,
  ((size) # Int |-> (n_after))
  ** (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after)
|--
  EX n_after_2 : Int,
  “ (partial_map_update_or_add_size M_before n n_after_2 data_x key_x) ”
  &&  ((size) # Int |-> (n_after_2))
  ** (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after_2)

noncomputable def pqdk_update_or_push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x)) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_update_or_add_pre M_before data_x key_x) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int |-> ((Znth data_x pos_values (0 : Int))))
  ** (intArray.missing_i pos data_x (0 : Int) data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)

noncomputable def pqdk_update_or_push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)

noncomputable def pqdk_update_or_push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_x : Int) (key_x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : ((0 : Int) <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)

noncomputable def pqdk_pop_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((( &( "result_key" ) )) # Int |->_)
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((( &( "result_data" ) )) # Int |->_)
  ** (intArray.full key n key_values)
  ** ((( &( "result_key" ) )) # Int |-> ((Znth (0 : Int) key_values (0 : Int))))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH2 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : ((0 : Int) <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def pqdk_pop_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH2 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : ((0 : Int) <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH2 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : ((0 : Int) <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (result_data) ((-1)) (pos_values)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH3 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : ((0 : Int) <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (result_data) ((-1)) (pos_values)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pqdk_pop_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pqdk_pop_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pqdk_pop_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pqdk_pop_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : ((0 : Int) < (n - 1))) (PreH3 : ((n - 1) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def pqdk_pop_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : ((0 : Int) < (n - 1))) (PreH3 : ((n - 1) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pqdk_pop_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : ((0 : Int) < (n - 1))) (PreH3 : ((n - 1) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped)) ,
  ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "data" ) )) # Ptr |-> (data))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "size" ) )) # Ptr |-> (size))
  ** ((( &( "data_bound" ) )) # Int |-> (data_bound))
  ** ((( &( "data_out" ) )) # Ptr |-> (data_out))
  ** ((( &( "key_out" ) )) # Ptr |-> (key_out))
  ** ((( &( "n0" ) )) # Int |-> (n))
  ** ((( &( "result_key" ) )) # Int |-> (result_key))
  ** ((( &( "result_data" ) )) # Int |-> (result_data))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pqdk_pop_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) ,
  (store_heap key data pos data_bound capacity M_before n)
|--
  EX key_values : (List Int), EX data_values : (List Int), EX pos_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
)

noncomputable def pqdk_pop_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n key_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> ((Znth (0 : Int) data_values (0 : Int))))
  ** ((key_out) # Int |-> ((Znth (0 : Int) key_values (0 : Int))))
|--
  EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ ((Znth (0 : Int) key_values (0 : Int)) = (Znth (0 : Int) key_values_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) data_values (0 : Int)) = (Znth (0 : Int) data_values_2 (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) data_values (0 : Int))) ” &&
  “ ((Znth (0 : Int) data_values (0 : Int)) < data_bound) ” &&
  “ (heap_representation M_before key_values_2 data_values_2 pos_values_2 data_bound n) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
  ** ((data_out) # Int |-> ((Znth (0 : Int) data_values (0 : Int))))
  ** ((key_out) # Int |-> ((Znth (0 : Int) key_values (0 : Int))))
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  TT && emp 
|--
  “ ((Znth (0 : Int) data_values (0 : Int)) < data_bound) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) data_values (0 : Int))) ”
  &&  emp
)

noncomputable def pqdk_pop_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((Znth (0 : Int) data_values (0 : Int)) < data_bound)

noncomputable def pqdk_pop_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((0 : Int) <= (Znth (0 : Int) data_values (0 : Int)))

noncomputable def pqdk_pop_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH3 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : ((0 : Int) <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (result_data) ((-1)) (pos_values)))
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped : (Int × Int), EX key_values_2 : (List Int), EX data_values_2 : (List Int), EX pos_values_2 : (List Int),
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values_2 (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values_2 (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values_2 data_values_2 pos_values_2 data_bound n popped) ”
  &&  ((size) # Int |-> (n))
  ** (intArray.full key n key_values_2)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values_2)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values_2)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (data_bound : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH3 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : ((0 : Int) <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  TT && emp 
|--
  EX popped : (Int × Int),
  “ (1 < n) ” &&
  “ ((Znth (0 : Int) key_values (0 : Int)) = (item_key (popped))) ” &&
  “ ((Znth (0 : Int) data_values (0 : Int)) = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values ((@replace_Znth Int) ((Znth (0 : Int) data_values (0 : Int))) ((-1)) (pos_values)) data_bound n popped) ”
  &&  emp
)

noncomputable def pqdk_pop_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((size) # Int |-> ((n - 1)))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped_2 : (Int × Int),
  “ (1 < n) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((n - 1) <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (partial_map_minimum M_before popped_2) ”
  &&  ((size) # Int |-> ((n - 1)))
  ** (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) data_values (0 : Int))) (data_values)))
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
|--
  EX popped_2 : (Int × Int),
  “ (1 < n) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((n - 1) <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped_2))) ” &&
  “ (result_data = (item_data (popped_2))) ” &&
  “ (partial_map_minimum M_before popped_2) ”
  &&  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1) (0 : Int))
)

noncomputable def pqdk_pop_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH3 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : ((0 : Int) <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (result_data) ((-1)) (pos_values)))
  ** ((size) # Int |-> ((0 : Int)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped))) ” &&
  “ (data_out_v = (item_data (popped))) ” &&
  “ (partial_map_minimum M_before popped) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1))
) ∨
(
forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (data_bound : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH3 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : ((0 : Int) <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) (result_data) ((-1)) (pos_values)))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
|--
  EX popped : (Int × Int),
  “ (result_data = (item_data (popped))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) = (n - 1)) ” &&
  “ (partial_map_minimum M_before popped) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1))
)

noncomputable def pqdk_pop_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : ((0 : Int) < (n - 1))) (PreH3 : ((n - 1) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped)) ,
  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1))
  ** ((size) # Int |-> ((n - 1)))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  EX popped_2 : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped_2))) ” &&
  “ (data_out_v = (item_data (popped_2))) ” &&
  “ (partial_map_minimum M_before popped_2) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1))

noncomputable def pqdk_pop_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) key_values (0 : Int))))
  ** (intArray.missing_i key (0 : Int) (0 : Int) n key_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pqdk_pop_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  (intArray.full key n key_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((data + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) data_values (0 : Int))))
  ** (intArray.missing_i data (0 : Int) (0 : Int) n data_values)
  ** (intArray.full key n key_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)

noncomputable def pqdk_pop_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (result_key = (Znth (0 : Int) key_values (0 : Int)))) (PreH2 : (result_data = (Znth (0 : Int) data_values (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : ((0 : Int) <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (result_key = (Znth (0 : Int) key_values (0 : Int))) ” &&
  “ (result_data = (Znth (0 : Int) data_values (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= result_data) ” &&
  “ (result_data < data_bound) ” &&
  “ (heap_representation M_before key_values data_values pos_values data_bound n) ”
  &&  (((pos + (result_data * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos result_data (0 : Int) data_bound pos_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.full data n data_values)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((data + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) data_values (0 : Int))))
  ** (intArray.missing_i data (n - 1) (0 : Int) n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** (intArray.full pos data_bound pos_values)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((pos + ((Znth (n - 1) data_values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos (Znth (n - 1) data_values (0 : Int)) (0 : Int) data_bound pos_values)
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.full key n key_values)
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((key + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) key_values (0 : Int))))
  ** (intArray.missing_i key (n - 1) (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full key n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key (0 : Int) (0 : Int) n key_values)
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** (intArray.full data n data_values)
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((data + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) data_values (0 : Int))))
  ** (intArray.missing_i data (n - 1) (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (key_values : (List Int)) (data_values : (List Int)) (pos_values : (List Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : ((0 : Int) <= (n - 1))) (PreH8 : ((n - 1) < n)) (PreH9 : ((0 : Int) <= (Znth (n - 1) data_values (0 : Int)))) (PreH10 : ((Znth (n - 1) data_values (0 : Int)) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped)) ,
  (intArray.full data n data_values)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ (1 < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (Znth (n - 1) data_values (0 : Int))) ” &&
  “ ((Znth (n - 1) data_values (0 : Int)) < data_bound) ” &&
  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped) ”
  &&  (((data + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i data (0 : Int) (0 : Int) n data_values)
  ** (intArray.full key n ((@replace_Znth Int) ((0 : Int)) ((Znth (n - 1) key_values (0 : Int))) (key_values)))
  ** (intArray.full pos data_bound ((@replace_Znth Int) ((Znth (n - 1) data_values (0 : Int))) ((0 : Int)) (pos_values)))
  ** ((size) # Int |-> (n))
  ** (intArray.undef_seg key n capacity)
  ** (intArray.undef_seg data n capacity)
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))

noncomputable def pqdk_pop_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (M_before : partial_map) (n : Int) (capacity : Int) (key : Int) (data : Int) (pos : Int) (size : Int) (data_bound : Int) (data_out : Int) (key_out : Int) (popped : (Int × Int)) (result_key : Int) (result_data : Int) ,
forall (PreH1 : (1 < n)) (PreH2 : ((0 : Int) < (n - 1))) (PreH3 : ((n - 1) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped)) ,
  ((size) # Int |-> ((n - 1)))
  ** (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1) (0 : Int))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((n - 1) <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (1 < n) ” &&
  “ ((0 : Int) < (n - 1)) ” &&
  “ ((n - 1) <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ (result_key = (item_key (popped))) ” &&
  “ (result_data = (item_data (popped))) ” &&
  “ (partial_map_minimum M_before popped) ”
  &&  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1) (0 : Int))
  ** ((size) # Int |-> ((n - 1)))
  ** ((data_out) # Int |-> (result_data))
  ** ((key_out) # Int |-> (result_key))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_pqdk_sift_up_safety_wit_1 : pqdk_sift_up_safety_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_up_safety_wit_2 : pqdk_sift_up_safety_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_up_safety_wit_3 : pqdk_sift_up_safety_wit_3 (programVariables := programVariables)
  proof_of_pqdk_sift_up_safety_wit_4 : pqdk_sift_up_safety_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_up_safety_wit_5 : pqdk_sift_up_safety_wit_5 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_1 : pqdk_sift_up_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_2 : pqdk_sift_up_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_3 : pqdk_sift_up_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_4 : pqdk_sift_up_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_5 : pqdk_sift_up_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_6 : pqdk_sift_up_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_7 : pqdk_sift_up_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_8 : pqdk_sift_up_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_9 : pqdk_sift_up_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_10 : pqdk_sift_up_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_11 : pqdk_sift_up_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_12 : pqdk_sift_up_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_13 : pqdk_sift_up_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_pqdk_sift_up_partial_solve_wit_14 : pqdk_sift_up_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_3 : pqdk_sift_down_safety_wit_3 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_4 : pqdk_sift_down_safety_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_5 : pqdk_sift_down_safety_wit_5 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_6 : pqdk_sift_down_safety_wit_6 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_7 : pqdk_sift_down_safety_wit_7 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_8 : pqdk_sift_down_safety_wit_8 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_9 : pqdk_sift_down_safety_wit_9 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_10 : pqdk_sift_down_safety_wit_10 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_2 : pqdk_sift_down_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_1 : pqdk_sift_down_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_2 : pqdk_sift_down_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_3 : pqdk_sift_down_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_4 : pqdk_sift_down_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_5 : pqdk_sift_down_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_6 : pqdk_sift_down_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_7 : pqdk_sift_down_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_8 : pqdk_sift_down_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_9 : pqdk_sift_down_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_10 : pqdk_sift_down_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_11 : pqdk_sift_down_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_12 : pqdk_sift_down_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_13 : pqdk_sift_down_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_14 : pqdk_sift_down_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_15 : pqdk_sift_down_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_pqdk_sift_down_partial_solve_wit_16 : pqdk_sift_down_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_pqdk_push_safety_wit_2 : pqdk_push_safety_wit_2 (programVariables := programVariables)
  proof_of_pqdk_push_safety_wit_3 : pqdk_push_safety_wit_3 (programVariables := programVariables)
  proof_of_pqdk_push_safety_wit_4 : pqdk_push_safety_wit_4 (programVariables := programVariables)
  proof_of_pqdk_push_return_wit_1 : pqdk_push_return_wit_1 (programVariables := programVariables)
  proof_of_pqdk_push_partial_solve_wit_1 : pqdk_push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_push_partial_solve_wit_2 : pqdk_push_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_push_partial_solve_wit_3 : pqdk_push_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_push_partial_solve_wit_4 : pqdk_push_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_return_wit_1 : pqdk_decrease_key_return_wit_1 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_partial_solve_wit_1 : pqdk_decrease_key_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_partial_solve_wit_2 : pqdk_decrease_key_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_partial_solve_wit_3 : pqdk_decrease_key_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_safety_wit_1 : pqdk_update_or_push_safety_wit_1 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_return_wit_1 : pqdk_update_or_push_return_wit_1 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_partial_solve_wit_1 : pqdk_update_or_push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_partial_solve_wit_2 : pqdk_update_or_push_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_partial_solve_wit_3 : pqdk_update_or_push_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_1 : pqdk_pop_safety_wit_1 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_2 : pqdk_pop_safety_wit_2 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_3 : pqdk_pop_safety_wit_3 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_4 : pqdk_pop_safety_wit_4 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_5 : pqdk_pop_safety_wit_5 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_6 : pqdk_pop_safety_wit_6 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_7 : pqdk_pop_safety_wit_7 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_8 : pqdk_pop_safety_wit_8 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_9 : pqdk_pop_safety_wit_9 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_10 : pqdk_pop_safety_wit_10 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_11 : pqdk_pop_safety_wit_11 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_12 : pqdk_pop_safety_wit_12 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_13 : pqdk_pop_safety_wit_13 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_14 : pqdk_pop_safety_wit_14 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_15 : pqdk_pop_safety_wit_15 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_16 : pqdk_pop_safety_wit_16 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_17 : pqdk_pop_safety_wit_17 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_18 : pqdk_pop_safety_wit_18 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_19 : pqdk_pop_safety_wit_19 (programVariables := programVariables)
  proof_of_pqdk_pop_safety_wit_20 : pqdk_pop_safety_wit_20 (programVariables := programVariables)
  proof_of_pqdk_pop_return_wit_2 : pqdk_pop_return_wit_2 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_1 : pqdk_pop_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_2 : pqdk_pop_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_3 : pqdk_pop_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_4 : pqdk_pop_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_5 : pqdk_pop_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_6 : pqdk_pop_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_7 : pqdk_pop_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_8 : pqdk_pop_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_9 : pqdk_pop_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_pqdk_pop_partial_solve_wit_10 : pqdk_pop_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_pqdk_sift_up_entail_wit_1 : pqdk_sift_up_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_up_entail_wit_2 : pqdk_sift_up_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_up_entail_wit_3 : pqdk_sift_up_entail_wit_3 (programVariables := programVariables)
  proof_of_pqdk_sift_up_entail_wit_4 : pqdk_sift_up_entail_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_up_return_wit_1 : pqdk_sift_up_return_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_up_return_wit_2 : pqdk_sift_up_return_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_1 : pqdk_sift_down_safety_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_down_safety_wit_2 : pqdk_sift_down_safety_wit_2 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_1 : pqdk_sift_down_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_3_1 : pqdk_sift_down_entail_wit_3_1 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_3_2 : pqdk_sift_down_entail_wit_3_2 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_3_3 : pqdk_sift_down_entail_wit_3_3 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_4 : pqdk_sift_down_entail_wit_4 (programVariables := programVariables)
  proof_of_pqdk_sift_down_entail_wit_5 : pqdk_sift_down_entail_wit_5 (programVariables := programVariables)
  proof_of_pqdk_sift_down_return_wit_1 : pqdk_sift_down_return_wit_1 (programVariables := programVariables)
  proof_of_pqdk_sift_down_return_wit_2 : pqdk_sift_down_return_wit_2 (programVariables := programVariables)
  proof_of_pqdk_push_safety_wit_1 : pqdk_push_safety_wit_1 (programVariables := programVariables)
  proof_of_pqdk_push_entail_wit_1 : pqdk_push_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_push_entail_wit_2 : pqdk_push_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_entail_wit_1 : pqdk_decrease_key_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_entail_wit_2 : pqdk_decrease_key_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_decrease_key_entail_wit_3 : pqdk_decrease_key_entail_wit_3 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_entail_wit_1 : pqdk_update_or_push_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_entail_wit_2 : pqdk_update_or_push_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_entail_wit_3 : pqdk_update_or_push_entail_wit_3 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_entail_wit_4_1 : pqdk_update_or_push_entail_wit_4_1 (programVariables := programVariables)
  proof_of_pqdk_update_or_push_entail_wit_4_2 : pqdk_update_or_push_entail_wit_4_2 (programVariables := programVariables)
  proof_of_pqdk_pop_entail_wit_1 : pqdk_pop_entail_wit_1 (programVariables := programVariables)
  proof_of_pqdk_pop_entail_wit_2 : pqdk_pop_entail_wit_2 (programVariables := programVariables)
  proof_of_pqdk_pop_entail_wit_3 : pqdk_pop_entail_wit_3 (programVariables := programVariables)
  proof_of_pqdk_pop_entail_wit_4 : pqdk_pop_entail_wit_4 (programVariables := programVariables)
  proof_of_pqdk_pop_return_wit_1 : pqdk_pop_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_goal
