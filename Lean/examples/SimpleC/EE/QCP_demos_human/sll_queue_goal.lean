import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.sll_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def enqueue_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) (PreH4 : (q_tail ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (retval_data = (0 : Int))) (PreH8 : (q_tail ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (retval_data = (0 : Int))) (PreH8 : (q_tail ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  (store_queue q l)

noncomputable def enqueue_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
|--
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)

noncomputable def enqueue_which_implies_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** (sllseg q_head q_tail l)
)

noncomputable def dequeue_return_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail ≠ (0 : Int))) ,
  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail ≠ (0 : Int))) ,
  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  (store_queue q (x :: l))

noncomputable def dequeue_partial_solve_wit_2 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (u : Int) (v : Int) (q_tail : Int) (q_head : Int) (q_head_next : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) ,
  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
|--
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_head_next))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)

noncomputable def dequeue_which_implies_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int, EX q_head_next : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX u : Int, EX v : Int, EX q_tail : Int, EX q_head : Int, EX q_head_next : Int,
  “ (q_tail ≠ (0 : Int)) ”
  &&  ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&((q_tail # "list")  ->ₛ "data")) # Int |-> (u))
  ** ((&((q_tail # "list")  ->ₛ "next")) # Ptr |-> (v))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (sllseg q_head_next q_tail l)
)

noncomputable def init_empty_queue_return_wit_1 : Prop :=
  (
forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval_head = (0 : Int))) (PreH6 : (retval_tail = (0 : Int))) ,
  ((&((retval_2 # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval_2 # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((retval # "queue")  ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&((retval # "queue")  ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))
) ∨
(
forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_data = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_head = (0 : Int))) (PreH8 : (retval_tail = (0 : Int))) ,
  ((&((retval_2 # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval_2 # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((retval # "queue")  ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&((retval # "queue")  ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))
)

noncomputable def init_empty_queue_return_wit_1_split_goal_spatial : Prop :=
  forall (retval : Int) (retval_head : Int) (retval_tail : Int) (retval_2 : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_data = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_head = (0 : Int))) (PreH8 : (retval_tail = (0 : Int))) ,
  ((&((retval_2 # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval_2 # "list")  ->ₛ "data")) # Int |-> (retval_data))
  ** ((&((retval # "queue")  ->ₛ "head")) # Ptr |-> (retval_2))
  ** ((&((retval # "queue")  ->ₛ "tail")) # Ptr |-> (retval_2))
|--
  (store_queue retval (@List.nil Int))

noncomputable def init_empty_queue_partial_solve_wit_1 : Prop :=
    TT && emp 
|--
  TT && emp 

noncomputable def init_empty_queue_partial_solve_wit_2 : Prop :=
  forall (retval : Int) (retval_head : Int) (retval_tail : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_head = (0 : Int))) (PreH3 : (retval_tail = (0 : Int))) ,
  ((&((retval # "queue")  ->ₛ "head")) # Ptr |-> (retval_head))
  ** ((&((retval # "queue")  ->ₛ "tail")) # Ptr |-> (retval_tail))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_head = (0 : Int)) ” &&
  “ (retval_tail = (0 : Int)) ”
  &&  ((&((retval # "queue")  ->ₛ "head")) # Ptr |-> (retval_head))
  ** ((&((retval # "queue")  ->ₛ "tail")) # Ptr |-> (retval_tail))


structure VC_Correct : Type where
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1
  proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1
  proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2
  proof_of_init_empty_queue_partial_solve_wit_1 : init_empty_queue_partial_solve_wit_1
  proof_of_init_empty_queue_partial_solve_wit_2 : init_empty_queue_partial_solve_wit_2
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1
  proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1
  proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1
  proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1

end SimpleC.EE.QCP_demos_human.sll_queue_goal
