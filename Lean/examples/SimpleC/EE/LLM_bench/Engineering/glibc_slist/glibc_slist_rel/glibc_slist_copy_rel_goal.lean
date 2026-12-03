import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal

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
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_lib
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

noncomputable def glibc_slist_clean_copy_safety_wit_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) (src : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) (glibc_slist_clean_copy_M (l1)) X)) ,
  ((( &( "copy" ) )) # Ptr |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "dst" ) )) # Ptr |->_)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_copy_safety_wit_2 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "copy" ) )) # Ptr |->_)
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  node l2)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_copy_safety_wit_3 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (l2 = (x :: l0))) (PreH4 : (node ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "copy" ) )) # Ptr |-> (retval))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_copy_safety_wit_4 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (retval_next = (0 : Int))) (PreH4 : (l2 = (x :: l0))) (PreH5 : (node ≠ (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "copy" ) )) # Ptr |-> (retval))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  “ False ”

noncomputable def glibc_slist_clean_copy_entail_wit_1 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) (src : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) (glibc_slist_clean_copy_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
|--
  EX l1_2 : (List Int), EX l2 : (List Int), EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1_2) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src src l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) l3)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) (glibc_slist_clean_copy_M (l1)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop ((@List.nil Int)) (l1) ((@List.nil Int)))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_copy_entail_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) (glibc_slist_clean_copy_M (l1)) X)) ,
  ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop ((@List.nil Int)) (l1) ((@List.nil Int)))) (glibc_slist_clean_copy_M_after_loop)) X)

noncomputable def glibc_slist_clean_copy_entail_wit_2 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (retval_next = (0 : Int))) (PreH4 : (l2 = (x :: l0))) (PreH5 : (node ≠ (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  EX lprefix : (List Int), EX lrest : (List Int), EX ldst : (List Int), EX v : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (ldst) ((v :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X) ” &&
  “ (node ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (l2 = (x :: l0)) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node lprefix)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst ldst)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval (v :: (@List.nil Int)))
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (x : Int) (l0 : (List Int)) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (retval_next = (0 : Int))) (PreH4 : (l2 = (x :: l0))) (PreH5 : (node ≠ (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l3) ((x :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (l1) (x) (l0)))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_copy_entail_wit_2_split_goal_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (x : Int) (l0 : (List Int)) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (retval_next = (0 : Int))) (PreH4 : (l2 = (x :: l0))) (PreH5 : (node ≠ (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l3) ((x :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (l1) (x) (l0)))) X)

noncomputable def glibc_slist_clean_copy_entail_wit_3 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l2 : (List Int)) (node : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) (lprefix : (List Int)) (lrest : (List Int)) (v : Int) (retval_2 : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X)) (PreH2 : (node ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (l2 = (x :: l0))) (PreH8 : (node ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval_2 l3)
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "copy" ) )) # Ptr |-> (retval))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node lprefix)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y lrest)
|--
  EX l1 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2_2) (l3_2))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  ((( &( "copy" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src y l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval_2 l3_2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l2 : (List Int)) (node : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) (lprefix : (List Int)) (lrest : (List Int)) (v : Int) (l3 : (List Int)) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (retval_next = (0 : Int))) (PreH9 : (l2 = (x :: l0))) (PreH10 : (node ≠ (0 : Int))) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node lprefix)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
|--
  EX l1 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (lrest) (l3))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src y l1)
)

noncomputable def glibc_slist_clean_copy_return_wit_1 : Prop :=
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) ,
forall (PreH1 : (node = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  node l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (l2_2) (l3_2)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3_2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) ,
forall (PreH1 : (node = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  node l2)
|--
  EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (l2_2) (l3)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l2_2)
)

noncomputable def glibc_slist_clean_copy_partial_solve_wit_1 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  node l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  EX x : Int, EX l0 : (List Int), EX y : Int,
  “ (l2 = (x :: l0)) ” &&
  “ (node ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)

noncomputable def glibc_slist_clean_copy_partial_solve_wit_2 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (node : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x :: l0))) (PreH2 : (node ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X)) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
|--
  “ (x = x) ” &&
  “ (l2 = (x :: l0)) ” &&
  “ (node ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (early_result ((List Int) × (List Int)) ((List Int) × (List Int))) ((List Int) × (List Int))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X) ”
  &&  ((&((node # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)

noncomputable def glibc_slist_clean_copy_partial_solve_wit_3 : Prop :=
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (src : Int) (l2 : (List Int)) (node : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) (retval : Int) (retval_next : Int) (lprefix : (List Int)) (lrest : (List Int)) (ldst : (List Int)) (v : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (ldst) ((v :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X)) (PreH2 : (node ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (l2 = (x :: l0))) (PreH8 : (node ≠ (0 : Int))) ,
  ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node lprefix)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst ldst)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval (v :: (@List.nil Int)))
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (ldst) ((v :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) ((List Int) × (List Int))) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (ldst) ((v :: (@List.nil Int))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X) ” &&
  “ (node ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (l2 = (x :: l0)) ” &&
  “ (node ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst ldst)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval (v :: (@List.nil Int)))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  src node lprefix)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y lrest)

noncomputable def glibc_slist_clean_copy_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (src : Int) ,
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1))
|--
  EX X : (((List Int) × (List Int)) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) (glibc_slist_clean_copy_M (l1_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1_2))
  **
  (ALL retval : Int,
  (EX l2_2 : (List Int), EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × (List Int))) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × (List Int))) (((@Prod.mk (List Int) (List Int)) (l2_2) (l3)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3))
  -*
  (EX l2 : (List Int),
  “ (glibc_slist_clean_copy_result l1 l2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l2)))


structure VC_Correct : Type where
  proof_of_glibc_slist_clean_copy_safety_wit_1 : glibc_slist_clean_copy_safety_wit_1
  proof_of_glibc_slist_clean_copy_safety_wit_2 : glibc_slist_clean_copy_safety_wit_2
  proof_of_glibc_slist_clean_copy_safety_wit_3 : glibc_slist_clean_copy_safety_wit_3
  proof_of_glibc_slist_clean_copy_safety_wit_4 : glibc_slist_clean_copy_safety_wit_4
  proof_of_glibc_slist_clean_copy_partial_solve_wit_1 : glibc_slist_clean_copy_partial_solve_wit_1
  proof_of_glibc_slist_clean_copy_partial_solve_wit_2 : glibc_slist_clean_copy_partial_solve_wit_2
  proof_of_glibc_slist_clean_copy_partial_solve_wit_3 : glibc_slist_clean_copy_partial_solve_wit_3
  proof_of_glibc_slist_clean_copy_entail_wit_1 : glibc_slist_clean_copy_entail_wit_1
  proof_of_glibc_slist_clean_copy_entail_wit_2 : glibc_slist_clean_copy_entail_wit_2
  proof_of_glibc_slist_clean_copy_entail_wit_3 : glibc_slist_clean_copy_entail_wit_3
  proof_of_glibc_slist_clean_copy_return_wit_1 : glibc_slist_clean_copy_return_wit_1
  proof_of_glibc_slist_clean_copy_low_level_spec_entail_high_level_spec : glibc_slist_clean_copy_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal
