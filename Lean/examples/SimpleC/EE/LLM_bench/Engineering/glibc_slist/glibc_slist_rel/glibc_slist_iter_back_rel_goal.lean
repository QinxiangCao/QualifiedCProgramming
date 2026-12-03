import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal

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
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_lib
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

noncomputable def glibc_slist_clean_iter_back_safety_wit_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_safety_wit_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_safety_wit_3 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next l2)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "sum" ) )) # Int |-> (retval))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
|--
  “ ((retval + v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + v)) ”
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next l2)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "sum" ) )) # Int |-> (retval))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
|--
  “ ((retval + v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + v)) ”
)

noncomputable def glibc_slist_clean_iter_back_safety_wit_3_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next l2)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "sum" ) )) # Int |-> (retval))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
|--
  “ ((retval + v) <= INT_MAX) ”

noncomputable def glibc_slist_clean_iter_back_safety_wit_3_split_goal_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next l2)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "sum" ) )) # Int |-> (retval))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
|--
  “ ((INT_MIN) <= (retval + v)) ”

noncomputable def glibc_slist_clean_iter_back_entail_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX v : Int, EX ltail : (List Int), EX x_next : Int,
  “ (range ltail) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next ltail)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (x_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : (l1 = (x_2 :: l0))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (range l1)) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (l0))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (x_2)))) X) ” &&
  “ (range l0) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_entail_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (x_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : (l1 = (x_2 :: l0))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (range l1)) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (l0))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (x_2)))) X)

noncomputable def glibc_slist_clean_iter_back_entail_wit_1_split_goal_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (x_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : (l1 = (x_2 :: l0))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (range l1)) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  (range l0)

noncomputable def glibc_slist_clean_iter_back_return_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next l2)
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
|--
  EX l2_2 : (List Int), EX r_2 : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2_2) (r_2)))) X) ” &&
  “ ((retval + v) = r_2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((v :: l2)) ((retval + v))))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_return_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (retval : Int) (l2 : (List Int)) (r : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH2 : (retval = r)) (PreH3 : (range ltail)) (PreH4 : (x ≠ (0 : Int))) ,
  ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((v :: l2)) ((retval + v))))) X)

noncomputable def glibc_slist_clean_iter_back_return_wit_2 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r)))) X) ” &&
  “ ((0 : Int) = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((@List.nil Int)) ((0 : Int))))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_return_wit_2_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((@List.nil Int)) ((0 : Int))))) X) ”

noncomputable def glibc_slist_clean_iter_back_return_wit_2_split_goal_spatial : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (range l1)) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  TT && emp 

noncomputable def glibc_slist_clean_iter_back_partial_solve_wit_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (v : Int) (ltail : (List Int)) (x_next : Int) ,
forall (PreH1 : (range ltail)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X)) (PreH3 : (x ≠ (0 : Int))) ,
  ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next ltail)
|--
  “ (range ltail) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X) ” &&
  “ (range ltail) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_next ltail)
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (x_next))

noncomputable def glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (x : Int) ,
  (“ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1))
|--
  EX X : (((List Int) × Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  (“ (range l1_2) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1_2)) X) ”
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

noncomputable def glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux : Prop :=
  forall (B : Type) (cont : (((List Int) × Int) -> ( MonadLib.MonadErr.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
  (“ (range l1) ” &&
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) (B)) ((glibc_slist_clean_iter_back_M (l1))) (cont)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1))
|--
  EX X_2 : (((List Int) × Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  (“ (range l1_2) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_M (l1_2)) X_2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2))
  **
  (ALL retval : Int,
  (EX l2_2 : (List Int), EX r_2 : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2_2) (r_2)))) X_2) ” &&
  “ (retval = r_2) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2))
  -*
  (EX l2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) (B)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r))))) (cont)) X) ” &&
  “ (retval = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2)))


structure VC_Correct : Type where
  proof_of_glibc_slist_clean_iter_back_safety_wit_1 : glibc_slist_clean_iter_back_safety_wit_1
  proof_of_glibc_slist_clean_iter_back_safety_wit_2 : glibc_slist_clean_iter_back_safety_wit_2
  proof_of_glibc_slist_clean_iter_back_partial_solve_wit_1 : glibc_slist_clean_iter_back_partial_solve_wit_1
  proof_of_glibc_slist_clean_iter_back_safety_wit_3 : glibc_slist_clean_iter_back_safety_wit_3
  proof_of_glibc_slist_clean_iter_back_entail_wit_1 : glibc_slist_clean_iter_back_entail_wit_1
  proof_of_glibc_slist_clean_iter_back_return_wit_1 : glibc_slist_clean_iter_back_return_wit_1
  proof_of_glibc_slist_clean_iter_back_return_wit_2 : glibc_slist_clean_iter_back_return_wit_2
  proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec
  proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux : glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal
