import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.sll_insert_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_insert_sort_goal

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

noncomputable def insertion_safety_wit_1 : Prop :=
  forall (l : (List Int)) (a : Int) (p : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH3 : (node ≠ (0 : Int))) ,
  ((( &( "node" ) )) # Ptr |-> (node))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** ((( &( "p2" ) )) # Ptr |-> (p2))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (a : Int) (p : Int) (node : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sll p l)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1)
  ** (sll p l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) ,
  TT && emp 
|--
  EX l1 : (List Int),
  “ (l = (l1 ++ l)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1)
)

noncomputable def insertion_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (l3 : (List Int)) (p2_v_data : Int) (p2_v_next : Int) ,
forall (PreH1 : ((x :: l0) = (p2_v_data :: l3))) (PreH2 : (x < a)) (PreH3 : (l2 = (x :: l0))) (PreH4 : (p2_v ≠ (0 : Int))) (PreH5 : (l = (l1 ++ l2))) (PreH6 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH7 : (node ≠ (0 : Int))) ,
  ((p2) # Ptr |-> (p2_v))
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (p2_v_data))
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (p2_v_next))
  ** (sll p2_v_next l3)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX p2_v_2 : Int,
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1_2) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) &((p2_v # "list")  ->ₛ "next") l1_2)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (p2_v_2))
  ** (sll p2_v_2 l2_2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (l3 : (List Int)) (p2_v_data : Int) ,
forall (PreH1 : (p2_v_data <= INT_MAX)) (PreH2 : (p2_v_data >= INT_MIN)) (PreH3 : ((x :: l0) = (p2_v_data :: l3))) (PreH4 : (x < a)) (PreH5 : (l2 = (x :: l0))) (PreH6 : (p2_v ≠ (0 : Int))) (PreH7 : (l = (l1 ++ l2))) (PreH8 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH9 : (node ≠ (0 : Int))) ,
  ((p2) # Ptr |-> (p2_v))
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (p2_v_data))
  ** (sllbseg ( &( "res" ) ) p2 l1)
|--
  EX l1_2 : (List Int),
  “ (l = (l1_2 ++ l3)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1_2) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  (sllbseg ( &( "res" ) ) &((p2_v # "list")  ->ₛ "next") l1_2)
)

noncomputable def insertion_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (res : Int) ,
forall (PreH1 : (p2_v = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH4 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  EX l0 : (List Int),
  “ (l0 = ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l))) ”
  &&  (sll res l0)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (res : Int) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (p2_v = (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH6 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  (sll res ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l)))
)

noncomputable def insertion_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (res : Int) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (p2_v = (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH6 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  (sll res ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l)))

noncomputable def insertion_return_wit_2 : Prop :=
  (
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) (res : Int) ,
forall (PreH1 : (x >= a)) (PreH2 : (l2 = (x :: l0))) (PreH3 : (p2_v ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH6 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  EX l0_2 : (List Int),
  “ (l0_2 = ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l))) ”
  &&  (sll res l0_2)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) (res : Int) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (a >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (x >= a)) (PreH6 : (l2 = (x :: l0))) (PreH7 : (p2_v ≠ (0 : Int))) (PreH8 : (l = (l1 ++ l2))) (PreH9 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH10 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  (sll res ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l)))
)

noncomputable def insertion_return_wit_2_split_goal_spatial : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) (res : Int) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (a >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (x >= a)) (PreH6 : (l2 = (x :: l0))) (PreH7 : (p2_v ≠ (0 : Int))) (PreH8 : (l = (l1 ++ l2))) (PreH9 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH10 : (node ≠ (0 : Int))) ,
  (sllseg res node l1)
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  (sll res ( SimpleC.EE.QCP_demos_LLM.insert  (a) (l)))

noncomputable def insertion_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v ≠ (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH4 : (node ≠ (0 : Int))) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
|--
  EX x : Int, EX l0 : (List Int), EX y : Int,
  “ (l2 = (x :: l0)) ” &&
  “ (p2_v ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)

noncomputable def insertion_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (x < a)) (PreH2 : (l2 = (x :: l0))) (PreH3 : (p2_v ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH6 : (node ≠ (0 : Int))) ,
  ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)
|--
  “ (p2_v ≠ (0 : Int)) ” &&
  “ (x < a) ” &&
  “ (l2 = (x :: l0)) ” &&
  “ (p2_v ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v (x :: l0))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |->_)

noncomputable def insertion_partial_solve_wit_3 : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (x >= a)) (PreH2 : (l2 = (x :: l0))) (PreH3 : (p2_v ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH6 : (node ≠ (0 : Int))) ,
  ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (node))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  “ (node = node) ” &&
  “ (x >= a) ” &&
  “ (l2 = (x :: l0)) ” &&
  “ (p2_v ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((p2) # Ptr |-> (node))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))

noncomputable def insertion_partial_solve_wit_4 : Prop :=
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1)) (PreH4 : (node ≠ (0 : Int))) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (node))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))
|--
  “ (node = node) ” &&
  “ (p2_v = (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.strict_upperbound  a l1) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((p2) # Ptr |-> (node))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (a))
  ** (sll p2_v l2)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (p2_v))

noncomputable def insertion_which_implies_wit_1 : Prop :=
  forall (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v ≠ (0 : Int))) ,
  ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
|--
  EX l3 : (List Int), EX p2_v_data : Int, EX p2_v_next : Int,
  “ (l2 = (p2_v_data :: l3)) ”
  &&  ((p2) # Ptr |-> (p2_v))
  ** ((&((p2_v # "list")  ->ₛ "data")) # Int |-> (p2_v_data))
  ** ((&((p2_v # "list")  ->ₛ "next")) # Ptr |-> (p2_v_next))
  ** (sll p2_v_next l3)

noncomputable def insertion_which_implies_wit_2 : Prop :=
  (
forall (l1 : (List Int)) (p2 : Int) (node : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v = node)) ,
  ((p2) # Ptr |-> (p2_v))
  ** (sllbseg ( &( "res" ) ) p2 l1)
|--
  EX res : Int,
  ((( &( "res" ) )) # Ptr |-> (res))
  ** (sllseg res node l1)
) ∨
(
forall (l1 : (List Int)) (p2 : Int) (node : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v = node)) ,
  ((p2) # Ptr |-> (p2_v))
  ** (sllbseg ( &( "res" ) ) p2 l1)
|--
  EX res : Int,
  ((( &( "res" ) )) # Ptr |-> (res))
  ** (sllseg res node l1)
)

noncomputable def insertion_sort_safety_wit_1 : Prop :=
  forall (l : (List Int)) (x : Int) ,
  ((( &( "res" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_sort_safety_wit_2 : Prop :=
  forall (l : (List Int)) (x : Int) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (Permutation l1 l0)) (PreH3 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  ((( &( "res" ) )) # Ptr |-> (res))
  ** (sll res l0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l2)
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_sort_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (x : Int) ,
  (sll x l)
|--
  EX l0 : (List Int), EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  l0) ”
  &&  (sll (0 : Int) l0)
  ** (sll x l2)
) ∨
(
forall (l : (List Int)) ,
  TT && emp 
|--
  EX l1 : (List Int),
  “ (l = (l1 ++ l)) ” &&
  “ (Permutation l1 (@List.nil Int)) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  (@List.nil Int)) ”
  &&  emp
)

noncomputable def insertion_sort_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) (retval : Int) (l0_2 : (List Int)) ,
forall (PreH1 : (l0_2 = ( SimpleC.EE.QCP_demos_LLM.insert  (p_data) (l0)))) (PreH2 : (l2 = (p_data :: l3))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (Permutation l1 l0)) (PreH6 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll retval l0_2)
  ** (sll p_next l3)
  ** ((( &( "q" ) )) # Ptr |-> (p_next))
|--
  EX l0_3 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ (Permutation l1_2 l0_3) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  l0_3) ”
  &&  (sll retval l0_3)
  ** (sll p_next l2_2)
  ** ((( &( "q" ) )) # Ptr |->_)
) ∨
(
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) (l3 : (List Int)) (p_data : Int) (l0_2 : (List Int)) ,
forall (PreH1 : (l0_2 = ( SimpleC.EE.QCP_demos_LLM.insert  (p_data) (l0)))) (PreH2 : (l2 = (p_data :: l3))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (Permutation l1 l0)) (PreH6 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  TT && emp 
|--
  EX l1_2 : (List Int),
  “ ((l1 ++ l2) = (l1_2 ++ l3)) ” &&
  “ (Permutation l1_2 ( SimpleC.EE.QCP_demos_LLM.insert  (p_data) (l0))) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  ( SimpleC.EE.QCP_demos_LLM.insert  (p_data) (l0))) ”
  &&  emp
)

noncomputable def insertion_sort_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll res l0)
  ** (sll p l2)
|--
  EX l0_2 : (List Int),
  “ (Permutation l l0_2) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  l0_2) ”
  &&  (sll res l0_2)
) ∨
(
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll p l2)
|--
  “ (Permutation l l0) ”
  &&  emp
)

noncomputable def insertion_sort_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll p l2)
|--
  “ (Permutation l l0) ”

noncomputable def insertion_sort_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll p l2)
|--
  TT && emp 

noncomputable def insertion_sort_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  (sll res l0)
  ** (sll p l2)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  l0) ”
  &&  (sll p l2)
  ** (sll res l0)

noncomputable def insertion_sort_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (Permutation l1 l0)) (PreH5 : ( SimpleC.EE.QCP_demos_LLM.increasing  l0)) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (p_data))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** (sll res l0)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ (l2 = (p_data :: l3)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ ( SimpleC.EE.QCP_demos_LLM.increasing  l0) ”
  &&  ((&((p # "list")  ->ₛ "data")) # Int |-> (p_data))
  ** (sll res l0)
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |->_)
  ** (sll p_next l3)

noncomputable def insertion_sort_which_implies_wit_1 : Prop :=
  forall (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  (sll p l2)
|--
  EX l3 : (List Int), EX p_data : Int, EX p_next : Int,
  “ (l2 = (p_data :: l3)) ”
  &&  ((&((p # "list")  ->ₛ "data")) # Int |-> (p_data))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)


structure VC_Correct : Type where
  proof_of_insertion_safety_wit_1 : insertion_safety_wit_1
  proof_of_insertion_partial_solve_wit_1 : insertion_partial_solve_wit_1
  proof_of_insertion_partial_solve_wit_2 : insertion_partial_solve_wit_2
  proof_of_insertion_partial_solve_wit_3 : insertion_partial_solve_wit_3
  proof_of_insertion_partial_solve_wit_4 : insertion_partial_solve_wit_4
  proof_of_insertion_which_implies_wit_1 : insertion_which_implies_wit_1
  proof_of_insertion_sort_safety_wit_1 : insertion_sort_safety_wit_1
  proof_of_insertion_sort_safety_wit_2 : insertion_sort_safety_wit_2
  proof_of_insertion_sort_partial_solve_wit_1 : insertion_sort_partial_solve_wit_1
  proof_of_insertion_sort_partial_solve_wit_2 : insertion_sort_partial_solve_wit_2
  proof_of_insertion_sort_which_implies_wit_1 : insertion_sort_which_implies_wit_1
  proof_of_insertion_entail_wit_1 : insertion_entail_wit_1
  proof_of_insertion_entail_wit_2 : insertion_entail_wit_2
  proof_of_insertion_return_wit_1 : insertion_return_wit_1
  proof_of_insertion_return_wit_2 : insertion_return_wit_2
  proof_of_insertion_which_implies_wit_2 : insertion_which_implies_wit_2
  proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1
  proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2
  proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1

end SimpleC.EE.QCP_demos_human.sll_insert_sort_goal
