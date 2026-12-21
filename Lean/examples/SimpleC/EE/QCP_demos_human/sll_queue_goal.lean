import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_queue_c_program
import SimpleC.EE.QCP_demos_human.sll_queue_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_human.sll_queue_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.sll_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sll_queue_c_program
open SimpleC.EE.QCP_demos_human.sll_def_h_program
open SimpleC.EE.QCP_demos_human.sll_queue_def_h_program
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_queue_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def enqueue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) (PreH4 : (q_tail ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (retval_data = (0 : Int))) (PreH8 : (q_tail ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (retval_data = (0 : Int))) (PreH8 : (q_tail ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  (store_queue q l)

noncomputable def enqueue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)

noncomputable def enqueue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
)

noncomputable def dequeue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  (store_queue q (x :: l))

noncomputable def dequeue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head : Int) (q_head_next : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)

noncomputable def dequeue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int, EX q_head_next : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int, EX q_head_next : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (u))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (v))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
)

noncomputable def init_empty_queue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval_head = (0 : Int))) (PreH6 : (retval_tail = (0 : Int))) ,
  ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((retval) # struct "queue") ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&(((retval) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))
) ∨
(
forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_data = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_head = (0 : Int))) (PreH8 : (retval_tail = (0 : Int))) ,
  ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((retval) # struct "queue") ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&(((retval) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))
)

noncomputable def init_empty_queue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_data = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_head = (0 : Int))) (PreH8 : (retval_tail = (0 : Int))) ,
  ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (retval_data))
  ** ((&(((retval) # struct "queue") ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&(((retval) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))

noncomputable def init_empty_queue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  TT && emp 

noncomputable def init_empty_queue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (retval : Int) (retval_head : Int) (retval_tail : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_head = (0 : Int))) (PreH3 : (retval_tail = (0 : Int))) ,
  ((&(((retval) # struct "queue") ->ₛ "head")) # Ptr |-> (retval_head))
  ** ((&(((retval) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval_tail))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_head = (0 : Int)) ” &&
  “ (retval_tail = (0 : Int)) ”
  &&  ((&(((retval) # struct "queue") ->ₛ "head")) # Ptr |-> (retval_head))
  ** ((&(((retval) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval_tail))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_init_empty_queue_partial_solve_wit_1 : init_empty_queue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_init_empty_queue_partial_solve_wit_2 : init_empty_queue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1 (programVariables := programVariables)
  proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1 (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sll_queue_goal
