import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.bst_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.Bst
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
  forall (tr : tree) (b : Int) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_2 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |->_)
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_3 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_entail_wit_1 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  EX tr0 : tree, EX l0 : tree, EX r0 : tree, EX b_key : Int, EX b_value : Int, EX b_left : Int, EX b_right : Int,
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  EX l0 : tree, EX r0 : tree, EX b_key : Int, EX b_value : Int, EX b_left : Int, EX b_right : Int,
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (l0) (b_key) (b_value) (r0))) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ”
  &&  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
)

noncomputable def insert_return_wit_1 : Prop :=
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key >= x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_1_split_goal_spatial : Prop :=
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_2 : Prop :=
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_2_split_goal_spatial : Prop :=
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_3 : Prop :=
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (retval))
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b ≠ (0 : Int))) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (retval))
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_3_split_goal_spatial : Prop :=
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b ≠ (0 : Int))) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (retval))
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_4 : Prop :=
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_4_split_goal_spatial : Prop :=
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) ,
  ((&((retval # "tree")  ->ₛ "key")) # Int |-> (x))
  ** ((&((retval # "tree")  ->ₛ "value")) # Int |-> (value))
  ** ((&((retval # "tree")  ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "tree")  ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))

noncomputable def insert_partial_solve_wit_1 : Prop :=
  forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b = (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  “ (b = (0 : Int)) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_tree b tr)

noncomputable def insert_partial_solve_wit_2_pure : Prop :=
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ”

noncomputable def insert_partial_solve_wit_2_aux : Prop :=
  forall (tr : tree) (x : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (x < b_key) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)

noncomputable def insert_partial_solve_wit_2 : Prop := insert_partial_solve_wit_2_pure -> insert_partial_solve_wit_2_aux

noncomputable def insert_partial_solve_wit_3_pure : Prop :=
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (x <= INT_MAX) ”

noncomputable def insert_partial_solve_wit_3_aux : Prop :=
  forall (tr : tree) (x : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_key < x) ” &&
  “ (x >= b_key) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_right r0)
  ** ((&((b # "tree")  ->ₛ "key")) # Int |-> (b_key))
  ** ((&((b # "tree")  ->ₛ "value")) # Int |-> (b_value))
  ** ((&((b # "tree")  ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&((b # "tree")  ->ₛ "right")) # Ptr |-> (b_right))

noncomputable def insert_partial_solve_wit_3 : Prop := insert_partial_solve_wit_3_pure -> insert_partial_solve_wit_3_aux

noncomputable def insert_low_level_spec_entail_high_level_spec : Prop :=
  forall (m : mapping) (b : Int) (x : Int) (value : Int) ,
  (“ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (Bst.store_map b m))
|--
  EX tr : tree,
  (“ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_tree b tr))
  **
  (ALL retval : Int,
  ((store_tree retval (tree_insert (x) (value) (tr))))
  -*
  ((Bst.store_map retval (map_insert (x) (value) (m)))))


structure VC_Correct : Type where
  proof_of_insert_safety_wit_1 : insert_safety_wit_1
  proof_of_insert_safety_wit_2 : insert_safety_wit_2
  proof_of_insert_safety_wit_3 : insert_safety_wit_3
  proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1
  proof_of_insert_partial_solve_wit_2_pure : insert_partial_solve_wit_2_pure
  proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2
  proof_of_insert_partial_solve_wit_3_pure : insert_partial_solve_wit_3_pure
  proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3
  proof_of_insert_entail_wit_1 : insert_entail_wit_1
  proof_of_insert_return_wit_1 : insert_return_wit_1
  proof_of_insert_return_wit_2 : insert_return_wit_2
  proof_of_insert_return_wit_3 : insert_return_wit_3
  proof_of_insert_return_wit_4 : insert_return_wit_4
  proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec

end SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_goal
