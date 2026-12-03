import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal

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
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_lib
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

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1)) X)) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "prev" ) )) # Ptr |->_)
  ** ((( &( "stop" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1)) X)) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "prev" ) )) # Ptr |->_)
  ** ((( &( "stop" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_3 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x ≠ st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "prev" ) )) # Ptr |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "stop" ) )) # Ptr |-> (st))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_4 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y = st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (st))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((s + v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + v)) ”
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y = st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (st))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((s + v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + v)) ”
)

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_4_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y = st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (st))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((s + v) <= INT_MAX) ”

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_4_split_goal_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y = st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (st))
  ** ((( &( "sum" ) )) # Int |-> (s))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((INT_MIN) <= (s + v)) ”

noncomputable def glibc_slist_clean_iter_back_2_safety_wit_5 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y = st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (node))
  ** ((( &( "sum" ) )) # Int |-> ((s + v)))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1)
|--
  EX l1_1 : (List Int), EX ldone : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) ((0 : Int)))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X) ” &&
  “ (range l1_1) ” &&
  “ ((INT_MIN) <= (0 : Int)) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1_1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) ldone)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1) ((0 : Int)))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1 ++ (@List.nil Int)))))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) ,
forall (PreH1 : (range l1)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1)) X)) ,
  ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1) ((0 : Int)))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1 ++ (@List.nil Int)))))) X)

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_2 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x ≠ st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX lpre : (List Int), EX l2_1 : (List Int), EX ldone_2 : (List Int), EX y : Int, EX v : Int, EX lrest : (List Int),
  “ (l2_1 = (v :: lrest)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone_2)) ((lpre ++ l2_1)) (s)))) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ st) ” &&
  “ (range lpre) ” &&
  “ (range l2_1) ” &&
  “ (range (lpre ++ l2_1)) ” &&
  “ (range l1) ” &&
  “ ((INT_MIN) <= s) ” &&
  “ (s <= INT_MAX) ” &&
  “ (glibc_slist_clean_iter_back_2_prev_case (0 : Int) lpre x x) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x lpre)
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x ≠ st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
|--
  EX y : Int, EX v : Int, EX lrest : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 ((v :: lrest)) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont ((((@List.nil Int) ++ (v :: lrest)) ++ ldone)) (((@List.nil Int) ++ (v :: lrest))) (s)))) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ st) ” &&
  “ (range (@List.nil Int)) ” &&
  “ (range (v :: lrest)) ” &&
  “ (range ((@List.nil Int) ++ (v :: lrest))) ” &&
  “ (range l1) ” &&
  “ ((INT_MIN) <= s) ” &&
  “ (s <= INT_MAX) ” &&
  “ (glibc_slist_clean_iter_back_2_prev_case (0 : Int) (@List.nil Int) x x) ”
  &&  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
)

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_3 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (y ≠ st)) (PreH2 : (l2_1 = (v :: lrest))) (PreH3 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (x ≠ st)) (PreH6 : (range lpre)) (PreH7 : (range l2_1)) (PreH8 : (range (lpre ++ l2_1))) (PreH9 : (range l1)) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX lpre_2 : (List Int), EX l2_1_2 : (List Int), EX ldone_2 : (List Int), EX y_2 : Int, EX v_2 : Int, EX lrest_2 : (List Int),
  “ (l2_1_2 = (v_2 :: lrest_2)) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1_2) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre_2 ++ l2_1_2) ++ ldone_2)) ((lpre_2 ++ l2_1_2)) (s)))) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ st) ” &&
  “ (range lpre_2) ” &&
  “ (range l2_1_2) ” &&
  “ (range (lpre_2 ++ l2_1_2)) ” &&
  “ (range l1) ” &&
  “ ((INT_MIN) <= s) ” &&
  “ (s <= INT_MAX) ” &&
  “ (glibc_slist_clean_iter_back_2_prev_case node lpre_2 y x) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y lpre_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y_2 st lrest_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (y ≠ st)) (PreH4 : (l2_1 = (v :: lrest))) (PreH5 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH6 : (node ≠ (0 : Int))) (PreH7 : (x ≠ st)) (PreH8 : (range lpre)) (PreH9 : (range l2_1)) (PreH10 : (range (lpre ++ l2_1))) (PreH11 : (range l1)) (PreH12 : ((INT_MIN) <= s)) (PreH13 : (s <= INT_MAX)) (PreH14 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
|--
  EX lpre_2 : (List Int), EX y_2 : Int, EX v_2 : Int, EX lrest_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 ((v_2 :: lrest_2)) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre_2 ++ (v_2 :: lrest_2)) ++ ldone)) ((lpre_2 ++ (v_2 :: lrest_2))) (s)))) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ st) ” &&
  “ (range lpre_2) ” &&
  “ (range (v_2 :: lrest_2)) ” &&
  “ (range (lpre_2 ++ (v_2 :: lrest_2))) ” &&
  “ (range l1) ” &&
  “ ((INT_MIN) <= s) ” &&
  “ (s <= INT_MAX) ” &&
  “ (glibc_slist_clean_iter_back_2_prev_case node lpre_2 y x) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x y lpre_2)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y_2 st lrest_2)
)

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_4 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (y = st)) (PreH3 : (l2_1 = (v :: lrest))) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH5 : (node ≠ (0 : Int))) (PreH6 : (x ≠ st)) (PreH7 : (range lpre)) (PreH8 : (range l2_1)) (PreH9 : (range (lpre ++ l2_1))) (PreH10 : (range l1)) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ((( &( "stop" ) )) # Ptr |-> (node))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX ldone_2 : (List Int), EX v_2 : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((v_2 :: ldone_2)) ((s + v))))) X) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |-> (x))
  ** ((( &( "prev" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "stop" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x (v_2 :: ldone_2))
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (p = (0 : Int))) (PreH4 : (y = st)) (PreH5 : (l2_1 = (v :: lrest))) (PreH6 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH7 : (node ≠ (0 : Int))) (PreH8 : (x ≠ st)) (PreH9 : (range lpre)) (PreH10 : (range l2_1)) (PreH11 : (range (lpre ++ l2_1))) (PreH12 : (range l1)) (PreH13 : ((INT_MIN) <= s)) (PreH14 : (s <= INT_MAX)) (PreH15 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX ldone_2 : (List Int), EX v_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ” &&
  “ (p = (0 : Int)) ” &&
  “ (node = x) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((v_2 :: ldone_2)) ((s + v))))) X) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 ldone_2)
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (v_2))
)

noncomputable def glibc_slist_clean_iter_back_2_entail_wit_5 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (y = st)) (PreH3 : (l2_1 = (v :: lrest))) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH5 : (node ≠ (0 : Int))) (PreH6 : (x ≠ st)) (PreH7 : (range lpre)) (PreH8 : (range l2_1)) (PreH9 : (range (lpre ++ l2_1))) (PreH10 : (range l1)) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "prev" ) )) # Ptr |-> (p))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node lpre)
  ** ((&((node # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX l1_1 : (List Int), EX ldone_2 : (List Int),
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) ((s + v)))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone_2))))) X) ” &&
  “ (range l1_1) ” &&
  “ ((INT_MIN) <= (s + v)) ” &&
  “ ((s + v) <= INT_MAX) ” &&
  “ (range l1) ”
  &&  ((( &( "prev" ) )) # Ptr |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x node l1_1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  node ldone_2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (p : Int) (st : Int) (s : Int) (lpre : (List Int)) (l2_1 : (List Int)) (ldone : (List Int)) (y : Int) (v : Int) (lrest : (List Int)) (node : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (y = st)) (PreH3 : (l2_1 = (v :: lrest))) (PreH4 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((lpre ++ l2_1) ++ ldone)) ((lpre ++ l2_1)) (s)))) X)) (PreH5 : (node ≠ (0 : Int))) (PreH6 : (x ≠ st)) (PreH7 : (range lpre)) (PreH8 : (range l2_1)) (PreH9 : (range (lpre ++ l2_1))) (PreH10 : (range l1)) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y st lrest)
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (lpre) ((s + v)))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((lpre ++ (v :: ldone)))))) X) ” &&
  “ ((INT_MIN) <= (s + v)) ” &&
  “ ((s + v) <= INT_MAX) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_2_return_wit_1 : Prop :=
  (
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x = st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  st ldone)
|--
  EX l2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r)))) X) ” &&
  “ (s = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2)
) ∨
(
forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x = st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (ldone) (s)))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_iter_back_2_return_wit_1_split_goal_1 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x = st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
|--
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (ldone) (s)))) X) ”

noncomputable def glibc_slist_clean_iter_back_2_return_wit_1_split_goal_spatial : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (st : Int) (s : Int) (l1_1 : (List Int)) (ldone : (List Int)) ,
forall (PreH1 : (x = st)) (PreH2 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int) ((List Int) × Int)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end ((l1_1 ++ ldone))))) X)) (PreH3 : (range l1_1)) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x st l1_1)
|--
  TT && emp 

noncomputable def glibc_slist_clean_iter_back_2_return_wit_2 : Prop :=
  forall (X : (((List Int) × Int) -> (Unit -> Prop))) (x : Int) (ldone : (List Int)) (v : Int) (sum : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) ((v :: ldone)) (sum)))) X)) (PreH2 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x (v :: ldone))
|--
  EX l2 : (List Int), EX r : Int,
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ ((List Int) × Int)) (((@Prod.mk (List Int) Int) (l2) (r)))) X) ” &&
  “ (sum = r) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2)

noncomputable def glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec : Prop :=
  forall (l1 : (List Int)) (x : Int) ,
  (“ (range l1) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1))
|--
  EX X : (((List Int) × Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  (“ (range l1_2) ” &&
  “ ((@MonadLib.safeExec Unit ((List Int) × Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_iter_back_2_M (l1_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x (0 : Int) l1_2))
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
  proof_of_glibc_slist_clean_iter_back_2_safety_wit_1 : glibc_slist_clean_iter_back_2_safety_wit_1
  proof_of_glibc_slist_clean_iter_back_2_safety_wit_2 : glibc_slist_clean_iter_back_2_safety_wit_2
  proof_of_glibc_slist_clean_iter_back_2_safety_wit_3 : glibc_slist_clean_iter_back_2_safety_wit_3
  proof_of_glibc_slist_clean_iter_back_2_safety_wit_5 : glibc_slist_clean_iter_back_2_safety_wit_5
  proof_of_glibc_slist_clean_iter_back_2_return_wit_2 : glibc_slist_clean_iter_back_2_return_wit_2
  proof_of_glibc_slist_clean_iter_back_2_safety_wit_4 : glibc_slist_clean_iter_back_2_safety_wit_4
  proof_of_glibc_slist_clean_iter_back_2_entail_wit_1 : glibc_slist_clean_iter_back_2_entail_wit_1
  proof_of_glibc_slist_clean_iter_back_2_entail_wit_2 : glibc_slist_clean_iter_back_2_entail_wit_2
  proof_of_glibc_slist_clean_iter_back_2_entail_wit_3 : glibc_slist_clean_iter_back_2_entail_wit_3
  proof_of_glibc_slist_clean_iter_back_2_entail_wit_4 : glibc_slist_clean_iter_back_2_entail_wit_4
  proof_of_glibc_slist_clean_iter_back_2_entail_wit_5 : glibc_slist_clean_iter_back_2_entail_wit_5
  proof_of_glibc_slist_clean_iter_back_2_return_wit_1 : glibc_slist_clean_iter_back_2_return_wit_1
  proof_of_glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal
