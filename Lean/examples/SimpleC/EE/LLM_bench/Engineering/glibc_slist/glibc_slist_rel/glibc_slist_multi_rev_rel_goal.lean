import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal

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
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib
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

noncomputable def rev_append_local_safety_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rev_append_local_entail_wit_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l1) (l2)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1_2) (l2_2))) (rev_append_local_M_loop_end)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l1) (l2)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X) ”
  &&  emp
)

noncomputable def rev_append_local_entail_wit_1_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l1) (l2)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)

noncomputable def rev_append_local_entail_wit_2 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (l1 = (x :: l0))) (PreH2 : (src ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ((&((src # "list")  ->ₛ "next")) # Ptr |-> (dst))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((src # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (src))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1_2) (l2_2))) (rev_append_local_M_loop_end)) X) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l2_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (x : Int) (l0 : (List Int)) ,
forall (PreH1 : (l1 = (x :: l0))) (PreH2 : (src ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l0) ((x :: l2)))) (rev_append_local_M_loop_end)) X) ”
  &&  emp
)

noncomputable def rev_append_local_entail_wit_2_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (x : Int) (l0 : (List Int)) ,
forall (PreH1 : (l1 = (x :: l0))) (PreH2 : (src ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l0) ((x :: l2)))) (rev_append_local_M_loop_end)) X)

noncomputable def rev_append_local_return_wit_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)
|--
  EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l2)) X) ”
  &&  emp
)

noncomputable def rev_append_local_return_wit_1_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l2)) X) ”

noncomputable def rev_append_local_return_wit_1_split_goal_spatial : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
|--
  TT && emp 

noncomputable def rev_append_local_partial_solve_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) ,
forall (PreH1 : (src ≠ (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)
|--
  EX x : Int, EX l0 : (List Int), EX y : Int,
  “ (l1 = (x :: l0)) ” &&
  “ (src ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ MretTy (List Int)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X) ”
  &&  ((&((src # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l0)
  ** ((&((src # "list")  ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)

noncomputable def glibc_slist_clean_multi_rev_safety_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X)) ,
  ((( &( "out" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_rev_entail_wit_1 : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) (@List.nil Int))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_rev_entail_wit_1_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X)

noncomputable def glibc_slist_clean_multi_rev_return_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
|--
  EX l3_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3_2)

noncomputable def glibc_slist_clean_multi_rev_partial_solve_wit_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) (@List.nil Int))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((rev_append_local_M (l1) ((@List.nil Int)))) ((rev_append_local_M (l2)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) (@List.nil Int))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)

noncomputable def glibc_slist_clean_multi_rev_partial_solve_wit_2_pure : Prop :=
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l2 : (List Int)) (x : Int) (y : Int) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((rev_append_local_M (l2)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "out" ) )) # Ptr |-> (retval))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l2) (l3)) X) ”
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l2 : (List Int)) (x : Int) (y : Int) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((rev_append_local_M (l2)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "out" ) )) # Ptr |-> (retval))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l2) (l3)) X) ”
)

noncomputable def glibc_slist_clean_multi_rev_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l2 : (List Int)) (x : Int) (y : Int) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((rev_append_local_M (l2)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "out" ) )) # Ptr |-> (retval))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l2) (l3)) X) ”

noncomputable def glibc_slist_clean_multi_rev_partial_solve_wit_2_aux : Prop :=
  forall (X : ((List Int) -> (Unit -> Prop))) (l2 : (List Int)) (y : Int) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((rev_append_local_M (l2)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l2) (l3)) X) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) ((rev_append_local_M (l2)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)

noncomputable def glibc_slist_clean_multi_rev_partial_solve_wit_2 : Prop := glibc_slist_clean_multi_rev_partial_solve_wit_2_pure -> glibc_slist_clean_multi_rev_partial_solve_wit_2_aux

noncomputable def glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2))
|--
  EX X : ((List Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1_2) (l2_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2))
  **
  (ALL retval : Int,
  (EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3))
  -*
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval ((l2).reverse ++ (l1).reverse))))

noncomputable def rev_append_local_low_level_spec_entail_low_level_spec_aux : Prop :=
  forall (B : Type) (cont : ((List Int) -> ( MonadLib.MonadErr.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (src : Int) (dst : Int) ,
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (B)) ((rev_append_local_M (l1) (l2))) (cont)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2))
|--
  EX X_2 : ((List Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l1_2) (l2_2)) X_2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2_2))
  **
  (ALL retval : Int,
  (EX l3_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3_2)) X_2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3_2))
  -*
  (EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (B)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) (cont)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)))


structure VC_Correct : Type where
  proof_of_rev_append_local_safety_wit_1 : rev_append_local_safety_wit_1
  proof_of_rev_append_local_partial_solve_wit_1 : rev_append_local_partial_solve_wit_1
  proof_of_glibc_slist_clean_multi_rev_safety_wit_1 : glibc_slist_clean_multi_rev_safety_wit_1
  proof_of_glibc_slist_clean_multi_rev_return_wit_1 : glibc_slist_clean_multi_rev_return_wit_1
  proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_1 : glibc_slist_clean_multi_rev_partial_solve_wit_1
  proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_2 : glibc_slist_clean_multi_rev_partial_solve_wit_2
  proof_of_rev_append_local_entail_wit_1 : rev_append_local_entail_wit_1
  proof_of_rev_append_local_entail_wit_2 : rev_append_local_entail_wit_2
  proof_of_rev_append_local_return_wit_1 : rev_append_local_return_wit_1
  proof_of_glibc_slist_clean_multi_rev_entail_wit_1 : glibc_slist_clean_multi_rev_entail_wit_1
  proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_2_pure : glibc_slist_clean_multi_rev_partial_solve_wit_2_pure
  proof_of_glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec
  proof_of_rev_append_local_low_level_spec_entail_low_level_spec_aux : rev_append_local_low_level_spec_entail_low_level_spec_aux

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal
