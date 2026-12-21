import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.functional_queue_c_program
import SimpleC.EE.QCP_demos_human.functional_queue_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_human.functional_queue_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.functional_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.functional_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.functional_queue_c_program
open SimpleC.EE.QCP_demos_human.sll_def_h_program
open SimpleC.EE.QCP_demos_human.functional_queue_def_h_program
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance functional_queue_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (x : Int) (p_v : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (p_v))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((p) # Ptr |-> (retval))
  ** (sll p_v l)
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 (x :: l))

noncomputable def push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (p_v : Int) ,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)
|--
  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)

noncomputable def pop_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (p : Int) (y : Int) ,
  (sll y l)
  ** ((p) # Ptr |-> (y))
|--
  EX p_v : Int,
  “ (x = x) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)

noncomputable def pop_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (p : Int) (p_v : Int) ,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x :: l))
|--
  EX y : Int,
  ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((p) # Ptr |-> (p_v))

noncomputable def pop_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (p : Int) (p_v : Int) (y : Int) ,
  ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((p) # Ptr |-> (y))
|--
  ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((p) # Ptr |-> (y))

noncomputable def enqueue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) ,
forall (PreH1 : (l = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (p_v))
  ** (sll p_v (x :: l2))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) (y : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = (l1 ++ (l2).reverse))) ,
  (sll y l2)
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (p_v))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) (y : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = (l1 ++ (l2).reverse))) ,
  (sll y l2)
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (p_v))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  (store_queue q l)

noncomputable def enqueue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) ,
forall (PreH1 : (l = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)

noncomputable def enqueue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX l1 : (List Int), EX l2 : (List Int), EX q_l1 : Int, EX q_l2 : Int,
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX l1 : (List Int), EX l2 : (List Int), EX q_l1 : Int, EX q_l2 : Int,
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
)

noncomputable def dequeue_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) ,
forall (PreH1 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l)
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l)
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (p_v : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l)
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)

noncomputable def dequeue_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (z : Int) (l1_tail : (List Int)) (p_v : Int) ,
forall (PreH1 : (l1 = (z :: l1_tail))) (PreH2 : (q_l1 ≠ (0 : Int))) (PreH3 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (z = x) ”
  &&  (store_queue q l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (z : Int) (l1_tail : (List Int)) (p_v : Int) ,
forall (PreH1 : (l1 = (z :: l1_tail))) (PreH2 : (q_l1 ≠ (0 : Int))) (PreH3 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (z = x) ”
  &&  (store_queue q l)
)

noncomputable def dequeue_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (z : Int) (l1_tail : (List Int)) (p_v : Int) ,
forall (PreH1 : (l1 = (z :: l1_tail))) (PreH2 : (q_l1 ≠ (0 : Int))) (PreH3 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (z = x) ”

noncomputable def dequeue_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (z : Int) (l1_tail : (List Int)) (p_v : Int) ,
forall (PreH1 : (l1 = (z :: l1_tail))) (PreH2 : (q_l1 ≠ (0 : Int))) (PreH3 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  (store_queue q (x :: l))

noncomputable def dequeue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (q_l1 = (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  (sll q_l2 l2)
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))

noncomputable def dequeue_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ ((l2).reverse = (x :: l)) ”
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ ((l2).reverse = (x :: l)) ”
)

noncomputable def dequeue_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ ((l2).reverse = (x :: l)) ”

noncomputable def dequeue_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ ((x :: l) = (x :: l)) ” &&
  “ (q_l1 = (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll retval (x :: l))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))

noncomputable def dequeue_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  dequeue_partial_solve_wit_3_pure (programVariables := programVariables) -> dequeue_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def dequeue_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) ,
forall (PreH1 : (q_l1 ≠ (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (q_l1 ≠ (0 : Int)) ” &&
  “ (q_l1 ≠ (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)

noncomputable def dequeue_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (retval : Int) ,
forall (PreH1 : (q_l1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll retval (x :: l))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))
|--
  “ (q_l1 = (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (retval))
  ** (sll retval (x :: l))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> ((0 : Int)))

noncomputable def dequeue_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (l1 : (List Int)) (l2 : (List Int)) (q_l1 : Int) (q_l2 : Int) (z : Int) (l1_tail : (List Int)) ,
forall (PreH1 : (l1 = (z :: l1_tail))) (PreH2 : (q_l1 ≠ (0 : Int))) (PreH3 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 (z :: l1_tail))
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
|--
  “ (l1 = (z :: l1_tail)) ” &&
  “ (q_l1 ≠ (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 (z :: l1_tail))
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)

noncomputable def dequeue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX l1 : (List Int), EX l2 : (List Int), EX q_l1 : Int, EX q_l2 : Int,
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX l1 : (List Int), EX l2 : (List Int), EX q_l1 : Int, EX q_l2 : Int,
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
  ** ((&(((q) # struct "queue") ->ₛ "l2")) # Ptr |-> (q_l2))
  ** (sll q_l2 l2)
)

noncomputable def dequeue_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (q_l1 : Int) (rev_l2 : (List Int)) ,
forall (PreH1 : ((x :: l) = rev_l2)) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 rev_l2)
|--
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 (x :: l))

noncomputable def dequeue_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (q : Int) (q_l1 : Int) ,
forall (PreH1 : (q_l1 ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 l1)
|--
  EX z : Int, EX l1_tail : (List Int),
  “ (l1 = (z :: l1_tail)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "l1")) # Ptr |-> (q_l1))
  ** (sll q_l1 (z :: l1_tail))
) ∨
(
forall (l1 : (List Int)) (q_l1 : Int) ,
forall (PreH1 : (q_l1 ≠ (0 : Int))) ,
  TT && emp 
|--
  EX z : Int, EX l1_tail : (List Int),
  “ (l1 = (z :: l1_tail)) ” &&
  “ (l1 = (z :: l1_tail)) ”
  &&  emp
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_push_return_wit_1 : push_return_wit_1 (programVariables := programVariables)
  proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pop_return_wit_1 : pop_return_wit_1 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_3 : dequeue_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_4 : dequeue_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_5 : dequeue_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_6 : dequeue_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_2 : dequeue_which_implies_wit_2 (programVariables := programVariables)
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1 (programVariables := programVariables)
  proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1 (programVariables := programVariables)
  proof_of_dequeue_return_wit_2 : dequeue_return_wit_2 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_3_pure : dequeue_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_3 : dequeue_which_implies_wit_3 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.functional_queue_goal
