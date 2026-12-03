import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.sll_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.sll_split_while_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib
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

noncomputable def split_while_safety_wit_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (pv : Int) (qv : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
  ** (sll pv l1)
  ** (sll qv l2)
  ** ((( &( "t" ) )) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def split_while_safety_wit_2 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (p_next : Int) (qv : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_head ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (qv))
  ** ((&((p_head # "list")  ->ₛ "data")) # Int |-> (x_data))
  ** ((&((p_head # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l1)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l_new)
  ** (sll qv l2)
  ** ((( &( "t" ) )) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def split_while_entail_wit_1 : Prop :=
  forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (pv : Int) (qv : Int) (x : Int) (p : Int) (q : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int))) X)) ,
  ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv))
  ** (sll x l)
  ** (sll pv (@List.nil Int))
  ** (sll qv (@List.nil Int))
|--
  EX l_2 : (List Int), EX l1 : (List Int), EX l2 : (List Int), EX pv_2 : Int, EX qv_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1) (l2)) X) ”
  &&  ((p) # Ptr |-> (pv_2))
  ** ((q) # Ptr |-> (qv_2))
  ** (sll x l_2)
  ** (sll pv_2 l1)
  ** (sll qv_2 l2)

noncomputable def split_while_entail_wit_2 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (pv : Int) (qv : Int) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv))
  ** (sll x l)
  ** (sll pv l1)
  ** (sll qv l2)
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX l1_new : (List Int), EX x_data : Int, EX x_next : Int, EX pv_2 : Int, EX qv_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (l_2 = (x_data :: l1_new)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_data))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
  ** ((p) # Ptr |-> (pv_2))
  ** ((q) # Ptr |-> (qv_2))
  ** (sll x_next l1_new)
  ** (sll pv_2 l1_2)
  ** (sll qv_2 l2_2)

noncomputable def split_while_entail_wit_3 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x_next : Int) (pv : Int) (qv : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data :: l1_new))) ,
  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_data))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (pv))
  ** ((p) # Ptr |-> (x))
  ** ((q) # Ptr |-> (qv))
  ** (sll x_next l1_new)
  ** (sll pv l1)
  ** (sll qv l2)
  ** ((( &( "t" ) )) # Ptr |-> (x_next))
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX l_new : (List Int), EX x_data_2 : Int, EX p_head : Int, EX p_next : Int, EX qv_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2_2) ((x_data_2 :: l1_2)))) (reversepair)) X) ” &&
  “ (l_2 = (x_data_2 :: l_new)) ” &&
  “ (p_head ≠ (0 : Int)) ”
  &&  ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (qv_2))
  ** ((&((p_head # "list")  ->ₛ "data")) # Int |-> (x_data_2))
  ** ((&((p_head # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l1_2)
  ** (sll x_next l_new)
  ** (sll qv_2 l2_2)
  ** ((( &( "t" ) )) # Ptr |->_)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data :: l1_new))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X) ”
  &&  emp
)

noncomputable def split_while_entail_wit_3_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data :: l1_new))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)

noncomputable def split_while_entail_wit_4 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (p_next : Int) (qv : Int) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l_new))) (PreH4 : (p_head ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (qv))
  ** ((&((p_head # "list")  ->ₛ "data")) # Int |-> (x_data))
  ** ((&((p_head # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l1)
  ** (sll x l_new)
  ** (sll qv l2)
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX l1_new : (List Int), EX x_data_2 : Int, EX x_data2 : Int, EX x_next : Int, EX p_head_2 : Int, EX qv_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_2) (l2_2) ((x_data_2 :: l1_2)))) (reversepair)) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (l_2 = (x_data2 :: l1_new)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_data2))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
  ** ((p) # Ptr |-> (p_head_2))
  ** ((q) # Ptr |-> (qv_2))
  ** (sll p_head_2 (x_data_2 :: l1_2))
  ** (sll qv_2 l2_2)
  ** (sll x_next l1_new)

noncomputable def split_while_entail_wit_5 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x_data2 : Int) (x_next : Int) (p_head : Int) (qv : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data2 :: l1_new))) ,
  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_data2))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (qv))
  ** ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (x))
  ** (sll p_head (x_data :: l1))
  ** (sll qv l2)
  ** (sll x_next l1_new)
  ** ((( &( "t" ) )) # Ptr |-> (x_next))
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX l_new : (List Int), EX x_data_2 : Int, EX x_data2_2 : Int, EX p_head_2 : Int, EX q_head : Int, EX q_next : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_new) ((x_data_2 :: l1_2)) ((x_data2_2 :: l2_2))) X) ” &&
  “ (l_2 = (x_data2_2 :: l_new)) ” &&
  “ (q_head ≠ (0 : Int)) ”
  &&  ((p) # Ptr |-> (p_head_2))
  ** ((q) # Ptr |-> (q_head))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x_data2_2))
  ** ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_next))
  ** (sll q_next l2_2)
  ** (sll p_head_2 (x_data_2 :: l1_2))
  ** (sll x_next l_new)
  ** ((( &( "t" ) )) # Ptr |->_)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x_data2 : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data2 :: l1_new))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l1_new) ((x_data :: l1)) ((x_data2 :: l2))) X) ”
  &&  emp
)

noncomputable def split_while_entail_wit_5_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l1_new : (List Int)) (x_data : Int) (x_data2 : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (l = (x_data2 :: l1_new))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l1_new) ((x_data :: l1)) ((x_data2 :: l2))) X)

noncomputable def split_while_entail_wit_6_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (x_data2 : Int) (p_head : Int) (q_head : Int) (q_next : Int) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_new) ((x_data :: l1)) ((x_data2 :: l2))) X)) (PreH2 : (l = (x_data2 :: l_new))) (PreH3 : (q_head ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (q_head))
  ** ((&((q_head # "list")  ->ₛ "data")) # Int |-> (x_data2))
  ** ((&((q_head # "list")  ->ₛ "next")) # Ptr |-> (q_next))
  ** (sll q_next l2)
  ** (sll p_head (x_data :: l1))
  ** (sll x l_new)
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX pv : Int, EX qv : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X) ”
  &&  ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv))
  ** (sll x l_2)
  ** (sll pv l1_2)
  ** (sll qv l2_2)

noncomputable def split_while_entail_wit_6_2 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (p_next : Int) (qv : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l_new))) (PreH4 : (p_head ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_head))
  ** ((q) # Ptr |-> (qv))
  ** ((&((p_head # "list")  ->ₛ "data")) # Int |-> (x_data))
  ** ((&((p_head # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l1)
  ** (sll x l_new)
  ** (sll qv l2)
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX pv : Int, EX qv_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X) ”
  &&  ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv_2))
  ** (sll x l_2)
  ** (sll pv l1_2)
  ** (sll qv_2 l2_2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l_new))) (PreH4 : (p_head ≠ (0 : Int))) ,
  (sll x l_new)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel ((@List.nil Int)) ((x_data :: l1)) (l2)) X) ”
  &&  emp
)

noncomputable def split_while_entail_wit_6_2_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l_new))) (PreH4 : (p_head ≠ (0 : Int))) ,
  (sll x l_new)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel ((@List.nil Int)) ((x_data :: l1)) (l2)) X) ”

noncomputable def split_while_entail_wit_6_2_split_goal_spatial : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_head : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l_new))) (PreH4 : (p_head ≠ (0 : Int))) ,
  (sll x l_new)
|--
  TT && emp 

noncomputable def split_while_return_wit_1 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (pv : Int) (qv : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  ((p) # Ptr |-> (pv))
  ** ((q) # Ptr |-> (qv))
  ** (sll x l)
  ** (sll pv l1)
  ** (sll qv l2)
|--
  EX s1 : (List Int), EX s2 : (List Int), EX pv' : Int, EX qv' : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (pv'))
  ** ((q) # Ptr |-> (qv'))
  ** (sll pv' s1)
  ** (sll qv' s2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”
  &&  emp
)

noncomputable def split_while_return_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”

noncomputable def split_while_return_wit_1_split_goal_spatial : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  TT && emp 


structure VC_Correct : Type where
  proof_of_split_while_safety_wit_1 : split_while_safety_wit_1
  proof_of_split_while_safety_wit_2 : split_while_safety_wit_2
  proof_of_split_while_entail_wit_1 : split_while_entail_wit_1
  proof_of_split_while_entail_wit_2 : split_while_entail_wit_2
  proof_of_split_while_entail_wit_4 : split_while_entail_wit_4
  proof_of_split_while_entail_wit_6_1 : split_while_entail_wit_6_1
  proof_of_split_while_entail_wit_3 : split_while_entail_wit_3
  proof_of_split_while_entail_wit_5 : split_while_entail_wit_5
  proof_of_split_while_entail_wit_6_2 : split_while_entail_wit_6_2
  proof_of_split_while_return_wit_1 : split_while_return_wit_1

end SimpleC.EE.QCP_demos_LLM.sll_split_while_goal
