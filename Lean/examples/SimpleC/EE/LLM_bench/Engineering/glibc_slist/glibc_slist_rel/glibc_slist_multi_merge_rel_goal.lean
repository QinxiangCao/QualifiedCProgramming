import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open MonadLib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib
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

noncomputable def glibc_slist_clean_multi_merge_safety_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_2 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_3 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_4 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_5 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_6 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (z))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_7 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_8 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |-> (x))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_9 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH2 : (cursor ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_10 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH2 : (cursor ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_11 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH3 : (cursor ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_12 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH3 : (cursor ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_13 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_14 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_15 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_16 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_17 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_18 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_19 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_20 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_21 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_22 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_23 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_24 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_25 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_26 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_27 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_28 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_29 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_30 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_31 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_32 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_33 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_34 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y_2 = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_35 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_36 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_37 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_38 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_39 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_40 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_41 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_42 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_43 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_44 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_45 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_46 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_47 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y_2 = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_48 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_49 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_50 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l2) ((@List.nil Int)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (l1 = (@List.nil Int)) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l2) ((@List.nil Int)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_2 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ (l1 = (@List.nil Int)) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_spatial : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  TT && emp 

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_2 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_2_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (z = (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_2 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (z = (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_3 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y = (0 : Int))) (PreH11 : (ty ≠ (0 : Int))) (PreH12 : (z ≠ (0 : Int))) (PreH13 : (y = (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH15 : (cursor ≠ (0 : Int))) (PreH16 : (x ≠ (0 : Int))) (PreH17 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_4 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y_2 = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y_2 = (0 : Int))) (PreH11 : (ty ≠ (0 : Int))) (PreH12 : (z ≠ (0 : Int))) (PreH13 : (y_2 = (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH15 : (cursor ≠ (0 : Int))) (PreH16 : (y ≠ (0 : Int))) (PreH17 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_5 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_6 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_7 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (z ≠ (0 : Int))) (PreH12 : (y_2 = (0 : Int))) (PreH13 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH14 : (cursor ≠ (0 : Int))) (PreH15 : (y ≠ (0 : Int))) (PreH16 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_8 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (z ≠ (0 : Int))) (PreH12 : (y = (0 : Int))) (PreH13 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH14 : (cursor ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) (PreH16 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_9 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : (ty ≠ (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_10 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (ty ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_11 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (z = (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int),
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_12 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (z = (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_13 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : (ty ≠ (0 : Int))) (PreH10 : (z ≠ (0 : Int))) (PreH11 : (y = (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_14 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y_2 = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : (ty ≠ (0 : Int))) (PreH10 : (z ≠ (0 : Int))) (PreH11 : (y_2 = (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_15 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_16 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_17 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y_2 = (0 : Int))) (PreH11 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH12 : (cursor ≠ (0 : Int))) (PreH13 : (y ≠ (0 : Int))) (PreH14 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_18 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y = (0 : Int))) (PreH11 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH12 : (cursor ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_19 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : (ty ≠ (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_20 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (ty ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_2 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_3 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_3_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”

noncomputable def glibc_slist_clean_multi_merge_return_wit_3_split_goal_spatial : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  TT && emp 

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_2 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_3 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_4 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_5 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_6 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_7 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_8 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_9 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_10 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_11 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_12 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_13 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_14 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_15 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_16 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_17 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_18 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_19 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (z = (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_20 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (z = (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((cursor # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&((cursor # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3))
|--
  EX X : ((List Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  EX l3_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1_2) (l2_2) (l3_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3_2))
  **
  (ALL retval : Int,
  (EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4_2))
  -*
  (EX l4 : (List Int),
  “ ((@Permutation Int) l4 ((l1 ++ l2) ++ l3)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)))


structure VC_Correct : Type where
  proof_of_glibc_slist_clean_multi_merge_safety_wit_1 : glibc_slist_clean_multi_merge_safety_wit_1
  proof_of_glibc_slist_clean_multi_merge_safety_wit_2 : glibc_slist_clean_multi_merge_safety_wit_2
  proof_of_glibc_slist_clean_multi_merge_safety_wit_3 : glibc_slist_clean_multi_merge_safety_wit_3
  proof_of_glibc_slist_clean_multi_merge_safety_wit_4 : glibc_slist_clean_multi_merge_safety_wit_4
  proof_of_glibc_slist_clean_multi_merge_safety_wit_5 : glibc_slist_clean_multi_merge_safety_wit_5
  proof_of_glibc_slist_clean_multi_merge_safety_wit_6 : glibc_slist_clean_multi_merge_safety_wit_6
  proof_of_glibc_slist_clean_multi_merge_safety_wit_7 : glibc_slist_clean_multi_merge_safety_wit_7
  proof_of_glibc_slist_clean_multi_merge_safety_wit_8 : glibc_slist_clean_multi_merge_safety_wit_8
  proof_of_glibc_slist_clean_multi_merge_safety_wit_9 : glibc_slist_clean_multi_merge_safety_wit_9
  proof_of_glibc_slist_clean_multi_merge_safety_wit_10 : glibc_slist_clean_multi_merge_safety_wit_10
  proof_of_glibc_slist_clean_multi_merge_safety_wit_11 : glibc_slist_clean_multi_merge_safety_wit_11
  proof_of_glibc_slist_clean_multi_merge_safety_wit_12 : glibc_slist_clean_multi_merge_safety_wit_12
  proof_of_glibc_slist_clean_multi_merge_safety_wit_13 : glibc_slist_clean_multi_merge_safety_wit_13
  proof_of_glibc_slist_clean_multi_merge_safety_wit_14 : glibc_slist_clean_multi_merge_safety_wit_14
  proof_of_glibc_slist_clean_multi_merge_safety_wit_15 : glibc_slist_clean_multi_merge_safety_wit_15
  proof_of_glibc_slist_clean_multi_merge_safety_wit_16 : glibc_slist_clean_multi_merge_safety_wit_16
  proof_of_glibc_slist_clean_multi_merge_safety_wit_17 : glibc_slist_clean_multi_merge_safety_wit_17
  proof_of_glibc_slist_clean_multi_merge_safety_wit_18 : glibc_slist_clean_multi_merge_safety_wit_18
  proof_of_glibc_slist_clean_multi_merge_safety_wit_19 : glibc_slist_clean_multi_merge_safety_wit_19
  proof_of_glibc_slist_clean_multi_merge_safety_wit_20 : glibc_slist_clean_multi_merge_safety_wit_20
  proof_of_glibc_slist_clean_multi_merge_safety_wit_21 : glibc_slist_clean_multi_merge_safety_wit_21
  proof_of_glibc_slist_clean_multi_merge_safety_wit_22 : glibc_slist_clean_multi_merge_safety_wit_22
  proof_of_glibc_slist_clean_multi_merge_safety_wit_23 : glibc_slist_clean_multi_merge_safety_wit_23
  proof_of_glibc_slist_clean_multi_merge_safety_wit_24 : glibc_slist_clean_multi_merge_safety_wit_24
  proof_of_glibc_slist_clean_multi_merge_safety_wit_25 : glibc_slist_clean_multi_merge_safety_wit_25
  proof_of_glibc_slist_clean_multi_merge_safety_wit_26 : glibc_slist_clean_multi_merge_safety_wit_26
  proof_of_glibc_slist_clean_multi_merge_safety_wit_27 : glibc_slist_clean_multi_merge_safety_wit_27
  proof_of_glibc_slist_clean_multi_merge_safety_wit_28 : glibc_slist_clean_multi_merge_safety_wit_28
  proof_of_glibc_slist_clean_multi_merge_safety_wit_29 : glibc_slist_clean_multi_merge_safety_wit_29
  proof_of_glibc_slist_clean_multi_merge_safety_wit_30 : glibc_slist_clean_multi_merge_safety_wit_30
  proof_of_glibc_slist_clean_multi_merge_safety_wit_31 : glibc_slist_clean_multi_merge_safety_wit_31
  proof_of_glibc_slist_clean_multi_merge_safety_wit_32 : glibc_slist_clean_multi_merge_safety_wit_32
  proof_of_glibc_slist_clean_multi_merge_safety_wit_33 : glibc_slist_clean_multi_merge_safety_wit_33
  proof_of_glibc_slist_clean_multi_merge_safety_wit_34 : glibc_slist_clean_multi_merge_safety_wit_34
  proof_of_glibc_slist_clean_multi_merge_safety_wit_35 : glibc_slist_clean_multi_merge_safety_wit_35
  proof_of_glibc_slist_clean_multi_merge_safety_wit_36 : glibc_slist_clean_multi_merge_safety_wit_36
  proof_of_glibc_slist_clean_multi_merge_safety_wit_37 : glibc_slist_clean_multi_merge_safety_wit_37
  proof_of_glibc_slist_clean_multi_merge_safety_wit_38 : glibc_slist_clean_multi_merge_safety_wit_38
  proof_of_glibc_slist_clean_multi_merge_safety_wit_39 : glibc_slist_clean_multi_merge_safety_wit_39
  proof_of_glibc_slist_clean_multi_merge_safety_wit_40 : glibc_slist_clean_multi_merge_safety_wit_40
  proof_of_glibc_slist_clean_multi_merge_safety_wit_41 : glibc_slist_clean_multi_merge_safety_wit_41
  proof_of_glibc_slist_clean_multi_merge_safety_wit_42 : glibc_slist_clean_multi_merge_safety_wit_42
  proof_of_glibc_slist_clean_multi_merge_safety_wit_43 : glibc_slist_clean_multi_merge_safety_wit_43
  proof_of_glibc_slist_clean_multi_merge_safety_wit_44 : glibc_slist_clean_multi_merge_safety_wit_44
  proof_of_glibc_slist_clean_multi_merge_safety_wit_45 : glibc_slist_clean_multi_merge_safety_wit_45
  proof_of_glibc_slist_clean_multi_merge_safety_wit_46 : glibc_slist_clean_multi_merge_safety_wit_46
  proof_of_glibc_slist_clean_multi_merge_safety_wit_47 : glibc_slist_clean_multi_merge_safety_wit_47
  proof_of_glibc_slist_clean_multi_merge_safety_wit_48 : glibc_slist_clean_multi_merge_safety_wit_48
  proof_of_glibc_slist_clean_multi_merge_safety_wit_49 : glibc_slist_clean_multi_merge_safety_wit_49
  proof_of_glibc_slist_clean_multi_merge_safety_wit_50 : glibc_slist_clean_multi_merge_safety_wit_50
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_1 : glibc_slist_clean_multi_merge_partial_solve_wit_1
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_2 : glibc_slist_clean_multi_merge_partial_solve_wit_2
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_3 : glibc_slist_clean_multi_merge_partial_solve_wit_3
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_4 : glibc_slist_clean_multi_merge_partial_solve_wit_4
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_5 : glibc_slist_clean_multi_merge_partial_solve_wit_5
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_6 : glibc_slist_clean_multi_merge_partial_solve_wit_6
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_7 : glibc_slist_clean_multi_merge_partial_solve_wit_7
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_8 : glibc_slist_clean_multi_merge_partial_solve_wit_8
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_9 : glibc_slist_clean_multi_merge_partial_solve_wit_9
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_10 : glibc_slist_clean_multi_merge_partial_solve_wit_10
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_11 : glibc_slist_clean_multi_merge_partial_solve_wit_11
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_12 : glibc_slist_clean_multi_merge_partial_solve_wit_12
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_13 : glibc_slist_clean_multi_merge_partial_solve_wit_13
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_14 : glibc_slist_clean_multi_merge_partial_solve_wit_14
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_15 : glibc_slist_clean_multi_merge_partial_solve_wit_15
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_16 : glibc_slist_clean_multi_merge_partial_solve_wit_16
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_17 : glibc_slist_clean_multi_merge_partial_solve_wit_17
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_18 : glibc_slist_clean_multi_merge_partial_solve_wit_18
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_19 : glibc_slist_clean_multi_merge_partial_solve_wit_19
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_20 : glibc_slist_clean_multi_merge_partial_solve_wit_20
  proof_of_glibc_slist_clean_multi_merge_entail_wit_1_1 : glibc_slist_clean_multi_merge_entail_wit_1_1
  proof_of_glibc_slist_clean_multi_merge_entail_wit_1_2 : glibc_slist_clean_multi_merge_entail_wit_1_2
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_1 : glibc_slist_clean_multi_merge_entail_wit_2_1
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_2 : glibc_slist_clean_multi_merge_entail_wit_2_2
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_3 : glibc_slist_clean_multi_merge_entail_wit_2_3
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_4 : glibc_slist_clean_multi_merge_entail_wit_2_4
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_5 : glibc_slist_clean_multi_merge_entail_wit_2_5
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_6 : glibc_slist_clean_multi_merge_entail_wit_2_6
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_7 : glibc_slist_clean_multi_merge_entail_wit_2_7
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_8 : glibc_slist_clean_multi_merge_entail_wit_2_8
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_9 : glibc_slist_clean_multi_merge_entail_wit_2_9
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_10 : glibc_slist_clean_multi_merge_entail_wit_2_10
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_11 : glibc_slist_clean_multi_merge_entail_wit_2_11
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_12 : glibc_slist_clean_multi_merge_entail_wit_2_12
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_13 : glibc_slist_clean_multi_merge_entail_wit_2_13
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_14 : glibc_slist_clean_multi_merge_entail_wit_2_14
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_15 : glibc_slist_clean_multi_merge_entail_wit_2_15
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_16 : glibc_slist_clean_multi_merge_entail_wit_2_16
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_17 : glibc_slist_clean_multi_merge_entail_wit_2_17
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_18 : glibc_slist_clean_multi_merge_entail_wit_2_18
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_19 : glibc_slist_clean_multi_merge_entail_wit_2_19
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_20 : glibc_slist_clean_multi_merge_entail_wit_2_20
  proof_of_glibc_slist_clean_multi_merge_return_wit_1 : glibc_slist_clean_multi_merge_return_wit_1
  proof_of_glibc_slist_clean_multi_merge_return_wit_2 : glibc_slist_clean_multi_merge_return_wit_2
  proof_of_glibc_slist_clean_multi_merge_return_wit_3 : glibc_slist_clean_multi_merge_return_wit_3
  proof_of_glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal
