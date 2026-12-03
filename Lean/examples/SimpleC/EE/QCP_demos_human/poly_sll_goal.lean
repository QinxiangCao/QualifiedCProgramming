import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.poly_sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.poly_sll_goal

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

noncomputable def reverse_safety_wit_1 : Prop :=
  forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((@sll (A)) storeA p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 : Prop :=
  (
forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (p : Int) ,
  ((@sll (A)) storeA p l)
|--
  EX l1 : (List (A)), EX l2 : (List (A)),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  ((@sll (A)) storeA (0 : Int) l1)
  ** ((@sll (A)) storeA p l2)
) ∨
(
forall (A : Type) (l : (List (A))) ,
  TT && emp 
|--
  “ (l = (((@List.nil (A))).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_1_split_goal_1 : Prop :=
  forall (A : Type) (l : (List (A))) ,
  (l = (((@List.nil (A))).reverse ++ l))

noncomputable def reverse_entail_wit_2 : Prop :=
  (
forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (w : Int) (v : Int) (x : (A)) (xs : (List (A))) (v_data : Int) (v_next : Int) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  ((&((v # "list")  ->ₛ "data")) # Ptr |-> (v_data))
  ** (storeA v_data x)
  ** ((&((v # "list")  ->ₛ "next")) # Ptr |-> (w))
  ** ((@sll (A)) storeA v_next xs)
  ** ((@sll (A)) storeA w l1)
|--
  EX l1_2 : (List (A)), EX l2_2 : (List (A)),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  ((@sll (A)) storeA v l1_2)
  ** ((@sll (A)) storeA v_next l2_2)
) ∨
(
forall (A : Type) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (v : Int) (x : (A)) (xs : (List (A))) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (l = (((x :: l1)).reverse ++ xs)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_2_split_goal_1 : Prop :=
  forall (A : Type) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (v : Int) (x : (A)) (xs : (List (A))) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  (l = (((x :: l1)).reverse ++ xs))

noncomputable def reverse_return_wit_1 : Prop :=
  (
forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((@sll (A)) storeA w l1)
  ** ((@sll (A)) storeA v l2)
|--
  ((@sll (A)) storeA w (l).reverse)
) ∨
(
forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((@sll (A)) storeA v l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_return_wit_1_split_goal_1 : Prop :=
  forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((@sll (A)) storeA v l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_return_wit_1_split_goal_spatial : Prop :=
  forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((@sll (A)) storeA v l2)
|--
  TT && emp 

noncomputable def reverse_partial_solve_wit_1 : Prop :=
  forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l : (List (A))) (l1 : (List (A))) (l2 : (List (A))) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) ,
  ((@sll (A)) storeA w l1)
  ** ((@sll (A)) storeA v l2)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (l = ((l1).reverse ++ l2)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((@sll (A)) storeA v l2)
  ** ((@sll (A)) storeA w l1)

noncomputable def reverse_which_implies_wit_1 : Prop :=
  forall (A : Type) (storeA : (Int -> ((A) -> Assertion))) (l2 : (List (A))) (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((@sll (A)) storeA v l2)
|--
  EX x : (A), EX xs : (List (A)), EX v_data : Int, EX v_next : Int,
  “ (l2 = (x :: xs)) ”
  &&  ((&((v # "list")  ->ₛ "data")) # Ptr |-> (v_data))
  ** (storeA v_data x)
  ** ((&((v # "list")  ->ₛ "next")) # Ptr |-> (v_next))
  ** ((@sll (A)) storeA v_next xs)


structure VC_Correct : Type where
  proof_of_reverse_safety_wit_1 : reverse_safety_wit_1
  proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1
  proof_of_reverse_which_implies_wit_1 : reverse_which_implies_wit_1
  proof_of_reverse_entail_wit_1 : reverse_entail_wit_1
  proof_of_reverse_entail_wit_2 : reverse_entail_wit_2
  proof_of_reverse_return_wit_1 : reverse_return_wit_1

end SimpleC.EE.QCP_demos_human.poly_sll_goal
