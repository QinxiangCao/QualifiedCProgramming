import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.functional_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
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

noncomputable def push_return_wit_1 : Prop :=
  forall (l : (List Int)) (p : Int) (x : Int) (p_v : Int) (retval : Int) (retval_next : Int) (retval_data : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_data = (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (p_v))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((p) # Ptr |-> (retval))
  ** (sll p_v l)
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 (x :: l))

noncomputable def push_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (p : Int) (p_v : Int) ,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)
|--
  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)

noncomputable def pop_return_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (p : Int) (y : Int) ,
  (sll y l)
  ** ((p) # Ptr |-> (y))
|--
  EX p_v : Int,
  “ (x = x) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)

noncomputable def pop_partial_solve_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (p : Int) (p_v : Int) ,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x :: l))
|--
  EX y : Int,
  ((&((p_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((&((p_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((p) # Ptr |-> (p_v))

noncomputable def pop_partial_solve_wit_2 : Prop :=
  forall (x : Int) (l : (List Int)) (p : Int) (p_v : Int) (y : Int) ,
  ((&((p_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((&((p_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((p) # Ptr |-> (y))
|--
  ((&((p_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((p_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l)
  ** ((p) # Ptr |-> (y))

noncomputable def enqueue_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX ql1 : Int, EX ql2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX ql1 : Int, EX ql2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
)

noncomputable def enqueue_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) (x : Int) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) (p_v : Int) ,
forall (PreH1 : (l = (l1 ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (p_v))
  ** (sll p_v (x :: l2))
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** (sll ql1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) (p_v : Int) (y : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = (l1 ++ (l2).reverse))) ,
  (sll y l2)
  ** ((&((p_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((p_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (p_v))
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** (sll ql1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) (p_v : Int) (y : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = (l1 ++ (l2).reverse))) ,
  (sll y l2)
  ** ((&((p_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((p_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (p_v))
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** (sll ql1 l1)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (l = (l1 ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
|--
  “ (l = (l1 ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql2 l2)
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** (sll ql1 l1)

noncomputable def dequeue_safety_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_2 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1 : (List Int)) (l2 : (List Int)) (retval : Int) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_entail_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX ql1 : Int, EX ql2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX ql1 : Int, EX ql2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
)

noncomputable def dequeue_entail_wit_2 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) (retval : Int) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll retval (l2).reverse)
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> ((0 : Int)))
  ** (sll ql1 l1)
|--
  EX rev_l2 : (List Int), EX ql1_2 : Int,
  “ ((x :: l) = rev_l2) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1_2))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> ((0 : Int)))
  ** (sll ql1_2 rev_l2)
) ∨
(
forall (x : Int) (l : (List Int)) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll ql1 l1)
|--
  “ ((l2).reverse = (x :: l)) ”
  &&  emp
)

noncomputable def dequeue_entail_wit_2_split_goal_1 : Prop :=
  forall (x : Int) (l : (List Int)) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll ql1 l1)
|--
  “ ((l2).reverse = (x :: l)) ”

noncomputable def dequeue_entail_wit_2_split_goal_spatial : Prop :=
  forall (x : Int) (l : (List Int)) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  (sll ql1 l1)
|--
  TT && emp 

noncomputable def dequeue_entail_wit_3 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 ≠ (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
|--
  EX ql1_2 : Int, EX ql2_2 : Int, EX l1_tail : (List Int), EX l2_2 : (List Int),
  “ (ql1_2 ≠ (0 : Int)) ” &&
  “ ((x :: l) = ((x :: l1_tail) ++ (l2_2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1_2))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2_2))
  ** (sll ql1_2 (x :: l1_tail))
  ** (sll ql2_2 l2_2)
) ∨
(
forall (x : Int) (l : (List Int)) (ql1 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 ≠ (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  TT && emp 
|--
  EX l1_tail : (List Int),
  “ (l1 = (x :: l1_tail)) ” &&
  “ ((x :: l) = ((x :: l1_tail) ++ (l2).reverse)) ”
  &&  emp
)

noncomputable def dequeue_entail_wit_4_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (rev_l2 : (List Int)) (ql1 : Int) ,
forall (PreH1 : ((x :: l) = rev_l2)) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> ((0 : Int)))
  ** (sll ql1 rev_l2)
|--
  EX ql1_2 : Int, EX ql2 : Int, EX l1_tail : (List Int), EX l2 : (List Int),
  “ ((x :: l) = ((x :: l1_tail) ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1_2))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1_2 (x :: l1_tail))
  ** (sll ql2 l2)
) ∨
(
forall (x : Int) (l : (List Int)) (rev_l2 : (List Int)) ,
forall (PreH1 : ((x :: l) = rev_l2)) ,
  TT && emp 
|--
  “ (rev_l2 = (rev_l2 ++ ((@List.nil Int)).reverse)) ”
  &&  emp
)

noncomputable def dequeue_entail_wit_4_1_split_goal_1 : Prop :=
  forall (x : Int) (l : (List Int)) (rev_l2 : (List Int)) ,
forall (PreH1 : ((x :: l) = rev_l2)) ,
  (rev_l2 = (rev_l2 ++ ((@List.nil Int)).reverse))

noncomputable def dequeue_entail_wit_4_2 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1_tail : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 ≠ (0 : Int))) (PreH2 : ((x :: l) = ((x :: l1_tail) ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 (x :: l1_tail))
  ** (sll ql2 l2)
|--
  EX ql1_2 : Int, EX ql2_2 : Int, EX l1_tail_2 : (List Int), EX l2_2 : (List Int),
  “ ((x :: l) = ((x :: l1_tail_2) ++ (l2_2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1_2))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2_2))
  ** (sll ql1_2 (x :: l1_tail_2))
  ** (sll ql2_2 l2_2)

noncomputable def dequeue_return_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (ql2 : Int) (l1_tail : (List Int)) (l2 : (List Int)) (p_v : Int) ,
forall (PreH1 : ((x :: l) = ((x :: l1_tail) ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql2 l2)
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) (ql2 : Int) (l1_tail : (List Int)) (l2 : (List Int)) (p_v : Int) ,
forall (PreH1 : ((x :: l) = ((x :: l1_tail) ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql2 l2)
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql2 : Int) (l1_tail : (List Int)) (l2 : (List Int)) (p_v : Int) ,
forall (PreH1 : ((x :: l) = ((x :: l1_tail) ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (p_v))
  ** (sll p_v l1_tail)
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql2 l2)
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : (ql1 = (0 : Int))) (PreH2 : ((x :: l) = (l1 ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)
  ** (sll ql2 l2)
|--
  “ (ql1 = (0 : Int)) ” &&
  “ ((x :: l) = (l1 ++ (l2).reverse)) ”
  &&  (sll ql2 l2)
  ** ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 l1)

noncomputable def dequeue_partial_solve_wit_2 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (ql1 : Int) (ql2 : Int) (l1_tail : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((x :: l) = ((x :: l1_tail) ++ (l2).reverse))) ,
  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql1 (x :: l1_tail))
  ** (sll ql2 l2)
|--
  “ ((x :: l) = ((x :: l1_tail) ++ (l2).reverse)) ”
  &&  ((&((q # "queue")  ->ₛ "l1")) # Ptr |-> (ql1))
  ** (sll ql1 (x :: l1_tail))
  ** ((&((q # "queue")  ->ₛ "l2")) # Ptr |-> (ql2))
  ** (sll ql2 l2)


structure VC_Correct : Type where
  proof_of_push_return_wit_1 : push_return_wit_1
  proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1
  proof_of_pop_return_wit_1 : pop_return_wit_1
  proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1
  proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1
  proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1
  proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2
  proof_of_dequeue_entail_wit_4_2 : dequeue_entail_wit_4_2
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1
  proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2
  proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1
  proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1
  proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2
  proof_of_dequeue_entail_wit_3 : dequeue_entail_wit_3
  proof_of_dequeue_entail_wit_4_1 : dequeue_entail_wit_4_1
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1

end SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal
