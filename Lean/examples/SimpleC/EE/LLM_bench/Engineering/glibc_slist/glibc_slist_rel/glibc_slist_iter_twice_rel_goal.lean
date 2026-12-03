import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal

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
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_lib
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

noncomputable def glibc_slist_clean_iter_twice_safety_wit_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_twice_M (l1)) X)) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH2 : (range l1)) ,
  ((( &( "sum" ) )) # Int |-> (s))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_3 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x_3 :: l0))) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH4 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((s + x_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + x_3)) ”
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x_3 :: l0))) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH4 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((s + x_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + x_3)) ”
)

noncomputable def glibc_slist_clean_iter_twice_safety_wit_3_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x_3 :: l0))) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH4 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((s + x_3) <= INT_MAX) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_3_split_goal_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x_3 :: l0))) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH4 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((INT_MIN) <= (s + x_3)) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_4 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x_3 :: l0))) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH4 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> ((s + x_3)))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_5 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l0 = (x_4 :: l0_2))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (l2 = (x_3 :: l0))) (PreH4 : (x_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH6 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> ((s + x_3)))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ (((s + x_3) + x_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((s + x_3) + x_4)) ”
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l0 = (x_4 :: l0_2))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (l2 = (x_3 :: l0))) (PreH4 : (x_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH6 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> ((s + x_3)))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ (((s + x_3) + x_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((s + x_3) + x_4)) ”
)

noncomputable def glibc_slist_clean_iter_twice_safety_wit_5_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l0 = (x_4 :: l0_2))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (l2 = (x_3 :: l0))) (PreH4 : (x_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH6 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> ((s + x_3)))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ (((s + x_3) + x_4) <= INT_MAX) ”

noncomputable def glibc_slist_clean_iter_twice_safety_wit_5_split_goal_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l0 = (x_4 :: l0_2))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (l2 = (x_3 :: l0))) (PreH4 : (x_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH6 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "sum" ) )) # Int |-> ((s + x_3)))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  “ ((INT_MIN) <= ((s + x_3) + x_4)) ”

noncomputable def glibc_slist_clean_iter_twice_entail_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_twice_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_2 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) ((0 : Int)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_twice_M (l1)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop ((@List.nil Int)) (l1) ((0 : Int)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_twice_entail_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_twice_M (l1)) X)) ,
  ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop ((@List.nil Int)) (l1) ((0 : Int)))) (glibc_slist_clean_iter_twice_M_loop_end)) X)

noncomputable def glibc_slist_clean_iter_twice_entail_wit_2_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l0 = (x_4 :: l0_2))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (l2 = (x_3 :: l0))) (PreH4 : (x_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH6 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) (((s + x_3) + x_4)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y_2 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l2_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (l0 = (x_4 :: l0_2))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (l2 = (x_3 :: l0))) (PreH8 : (x_2 ≠ (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH10 : (range l1)) ,
  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  EX l1_3 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l0_2) (((s + x_3) + x_4)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y_2 l1_3)
)

noncomputable def glibc_slist_clean_iter_twice_entail_wit_2_2 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (l2 = (x_3 :: l0))) (PreH3 : (x_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH5 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) ((s + x_3)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_3 >= INT_MIN)) (PreH3 : (y = (0 : Int))) (PreH4 : (l2 = (x_3 :: l0))) (PreH5 : (x_2 ≠ (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH7 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  EX l1_3 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) ((@List.nil Int)) ((s + x_3)))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y l1_3)
)

noncomputable def glibc_slist_clean_iter_twice_return_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) ,
forall (PreH1 : (x_2 = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH3 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l2)
|--
  EX l2_2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2_2) (r)))) X) ” &&
  “ (s = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) ,
forall (PreH1 : (x_2 = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH3 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l2)
|--
  EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2_2) (s)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2)
)

noncomputable def glibc_slist_clean_iter_twice_partial_solve_wit_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) ,
forall (PreH1 : (x_2 ≠ (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH3 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l2)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y : Int,
  “ (l2 = (x_3 :: l0)) ” &&
  “ (x_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)

noncomputable def glibc_slist_clean_iter_twice_partial_solve_wit_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (s : Int) (l1_2 : (List Int)) (l2 : (List Int)) (x_2 : Int) (x_3 : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (l2 = (x_3 :: l0))) (PreH3 : (x_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X)) (PreH5 : (range l1)) ,
  ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_2 : Int,
  “ (l0 = (x_4 :: l0_2)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (l2 = (x_3 :: l0)) ” &&
  “ (x_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X) ” &&
  “ (range l1) ”
  &&  ((&((y # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x_2 # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((x_2 # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x_2 l1_2)

noncomputable def glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (x : Int) ,
  (“ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1))
|--
  EX X : (((List Int) × Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  (“ (range l1_2) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_twice_M (l1_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2))
  **
  (ALL retval : Int,
  (EX l2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r)))) X) ” &&
  “ (retval = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2))
  -*
  (“ (retval = (list_sum (l1))) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)))


structure VC_Correct : Type where
  proof_of_glibc_slist_clean_iter_twice_safety_wit_1 : glibc_slist_clean_iter_twice_safety_wit_1
  proof_of_glibc_slist_clean_iter_twice_safety_wit_2 : glibc_slist_clean_iter_twice_safety_wit_2
  proof_of_glibc_slist_clean_iter_twice_safety_wit_4 : glibc_slist_clean_iter_twice_safety_wit_4
  proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_1 : glibc_slist_clean_iter_twice_partial_solve_wit_1
  proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_2 : glibc_slist_clean_iter_twice_partial_solve_wit_2
  proof_of_glibc_slist_clean_iter_twice_safety_wit_3 : glibc_slist_clean_iter_twice_safety_wit_3
  proof_of_glibc_slist_clean_iter_twice_safety_wit_5 : glibc_slist_clean_iter_twice_safety_wit_5
  proof_of_glibc_slist_clean_iter_twice_entail_wit_1 : glibc_slist_clean_iter_twice_entail_wit_1
  proof_of_glibc_slist_clean_iter_twice_entail_wit_2_1 : glibc_slist_clean_iter_twice_entail_wit_2_1
  proof_of_glibc_slist_clean_iter_twice_entail_wit_2_2 : glibc_slist_clean_iter_twice_entail_wit_2_2
  proof_of_glibc_slist_clean_iter_twice_return_wit_1 : glibc_slist_clean_iter_twice_return_wit_1
  proof_of_glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal
