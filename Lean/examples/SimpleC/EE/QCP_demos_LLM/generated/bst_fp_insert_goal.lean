import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.bst_fp_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_fp_insert_goal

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

noncomputable def insert_safety_wit_1 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((( &( "fa" ) )) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((b) # Ptr |-> (b_v))
  ** (store_tree b_v (0 : Int) tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_2 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def insert_safety_wit_3 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_4 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |->_)
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |->_)
  ** ((&((retval # "tree")  ->ₛ "father")) # Ptr |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v fa tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_5 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |->_)
  ** ((&((retval # "tree")  ->ₛ "father")) # Ptr |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v fa tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_entail_wit_1 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v (0 : Int) tr)
|--
  EX pt0 : partial_tree, EX tr0 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b b (0 : Int) (0 : Int) pt0)
  ** ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) tr0)
) ∨
(
forall (tr : tree) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  TT && emp 
|--
  “ ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr))) ”
  &&  emp
)

noncomputable def insert_entail_wit_1_split_goal_1 : Prop :=
  forall (tr : tree) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr)))

noncomputable def insert_entail_wit_2 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX l0 : tree, EX r0 : tree, EX b_v_2 : Int, EX b_v_key : Int, EX b_v_father : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (b_v_father = fa) ” &&
  “ (tr0_2 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b_2) # Ptr |-> (b_v_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0_2)
  ** ((&((b_v_2 # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v_2 # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v_2 # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v_2 # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&((b_v_2 # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** (store_tree b_v fa tr0)
|--
  EX pt0_2 : partial_tree, EX l0 : tree, EX r0 : tree, EX b_v_key : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) ((make_tree (l0) (b_v_key) (b_v_value) (r0)))))) = (tree_insert (x) (value) (tr))) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ”
  &&  (store_ptb b_2 b fa (0 : Int) pt0_2)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (fa))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
)

noncomputable def insert_entail_wit_3_1 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (x < b_v_key)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : (b_v ≠ (0 : Int))) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (b_v_father = fa)) (PreH9 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v # "tree")  ->ₛ "left") b b_v (0 : Int) pt0_2)
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (x < b_v_key)) (PreH5 : (INT_MIN <= x)) (PreH6 : (x <= INT_MAX)) (PreH7 : (b_v ≠ (0 : Int))) (PreH8 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
|--
  EX pt0_2 : partial_tree,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (l0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v # "tree")  ->ₛ "left") b b_v (0 : Int) pt0_2)
)

noncomputable def insert_entail_wit_3_2 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_key < x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (b_v ≠ (0 : Int))) (PreH6 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v # "tree")  ->ₛ "right") b b_v (0 : Int) pt0_2)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_left : Int) ,
forall (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key < x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
|--
  EX pt0_2 : partial_tree,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (r0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v # "tree")  ->ₛ "right") b b_v (0 : Int) pt0_2)
)

noncomputable def insert_return_wit_1 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_key >= x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (b_v ≠ (0 : Int))) (PreH6 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (b_2 : Int) (b_v : Int) (fa : Int) (b_v_key : Int) (b_v_father : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((&((b_v # "tree")  ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&((b_v # "tree")  ->ₛ "father")) # Ptr |-> (b_v_father))
  ** ((&((b_v # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((b_v # "tree")  ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&((b_v # "tree")  ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_2 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "father")) # Ptr |-> (fa))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v fa tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b_v = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "father")) # Ptr |-> (fa))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v fa tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_insert (x) (value) (tr)))
)

noncomputable def insert_partial_solve_wit_1 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v = (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  “ (b_v = (0 : Int)) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)

noncomputable def insert_low_level_spec_entail_high_level_spec : Prop :=
  forall (m : mapping) (b : Int) (x : Int) (value : Int) ,
  (EX b_v : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v))
  ** (Bst.store_map b_v m))
|--
  EX tr : tree,
  (EX b_v_3 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 (0 : Int) tr))
  **
  (  (EX b_v_4 : Int,
  ((b) # Ptr |-> (b_v_4))
  ** (store_tree b_v_4 (0 : Int) (tree_insert (x) (value) (tr))))
  -*
  (EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (Bst.store_map b_v_2 (map_insert (x) (value) (m)))))


structure VC_Correct : Type where
  proof_of_insert_safety_wit_1 : insert_safety_wit_1
  proof_of_insert_safety_wit_2 : insert_safety_wit_2
  proof_of_insert_safety_wit_3 : insert_safety_wit_3
  proof_of_insert_safety_wit_4 : insert_safety_wit_4
  proof_of_insert_safety_wit_5 : insert_safety_wit_5
  proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1
  proof_of_insert_entail_wit_1 : insert_entail_wit_1
  proof_of_insert_entail_wit_2 : insert_entail_wit_2
  proof_of_insert_entail_wit_3_1 : insert_entail_wit_3_1
  proof_of_insert_entail_wit_3_2 : insert_entail_wit_3_2
  proof_of_insert_return_wit_1 : insert_return_wit_1
  proof_of_insert_return_wit_2 : insert_return_wit_2
  proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec

end SimpleC.EE.QCP_demos_LLM.generated.bst_fp_insert_goal
