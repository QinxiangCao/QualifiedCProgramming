import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.dll_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal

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

noncomputable def enqueue_safety_wit_1 : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_2 : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_3 : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_4 : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (qtail ≠ (0 : Int))) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH5 : (qtailnext = (0 : Int))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (p))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((qtail # "list")  ->ₛ "next")) # Ptr |-> (p))
  ** ((&((qtail # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail # "list")  ->ₛ "data")) # Int |-> (qtailv))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX qhead : Int, EX qtail : Int,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX qhead : Int, EX qtail : Int,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
)

noncomputable def enqueue_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  EX l0 : (List Int), EX qtailv : Int, EX qtail_2 : Int, EX qhead_2 : Int, EX qtailnext : Int, EX qtailprev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (qtail_2 ≠ (0 : Int)) ” &&
  “ (qhead_2 ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (qtailv :: (@List.nil Int)))) ” &&
  “ (qtailnext = (0 : Int)) ”
  &&  (dllseg qhead_2 qtail_2 (0 : Int) qtailprev l0)
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail_2))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead_2))
  ** ((&((qtail_2 # "list")  ->ₛ "next")) # Ptr |-> (qtailnext))
  ** ((&((qtail_2 # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail_2 # "list")  ->ₛ "data")) # Int |-> (qtailv))
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
) ∨
(
forall (l : (List Int)) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
|--
  EX l0 : (List Int), EX qtailv : Int, EX qtailprev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (qtail ≠ (0 : Int)) ” &&
  “ (qhead ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (qtailv :: (@List.nil Int)))) ”
  &&  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&((qtail # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((qtail # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail # "list")  ->ₛ "data")) # Int |-> (qtailv))
)

noncomputable def enqueue_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (retval))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_return_wit_2 : Prop :=
  (
forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (qtail ≠ (0 : Int))) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH5 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (p))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((qtail # "list")  ->ₛ "next")) # Ptr |-> (p))
  ** ((&((qtail # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail # "list")  ->ₛ "data")) # Int |-> (qtailv))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (qtail ≠ (0 : Int))) (PreH7 : (qhead ≠ (0 : Int))) (PreH8 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH9 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (p))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((qtail # "list")  ->ₛ "next")) # Ptr |-> (p))
  ** ((&((qtail # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail # "list")  ->ₛ "data")) # Int |-> (qtailv))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_2_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (qtail ≠ (0 : Int))) (PreH7 : (qhead ≠ (0 : Int))) (PreH8 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH9 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (p))
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((qtail # "list")  ->ₛ "next")) # Ptr |-> (p))
  ** ((&((qtail # "list")  ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&((qtail # "list")  ->ₛ "data")) # Int |-> (qtailv))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) ,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))

noncomputable def dequeue_safety_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (qhead))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_2 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (qhead))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_3 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) (p : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (l = (headv :: l0))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> (p))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_entail_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX qhead : Int, EX qtail : Int, EX qheadnext : Int,
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX qhead : Int, EX qtail : Int, EX qheadnext : Int,
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
)

noncomputable def dequeue_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext ≠ (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  EX qhead_2 : Int, EX qtail_2 : Int, EX headv : Int, EX qheadnext_2 : Int, EX l0 : (List Int),
  “ (qhead_2 ≠ (0 : Int)) ” &&
  “ (l = (headv :: l0)) ”
  &&  ((&((qhead_2 # "list")  ->ₛ "prev")) # Ptr |-> (qhead))
  ** ((&((qhead_2 # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qhead_2 # "list")  ->ₛ "next")) # Ptr |-> (qheadnext_2))
  ** (dllseg qheadnext_2 (0 : Int) qhead_2 qtail_2 l0)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead_2))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail_2))
) ∨
(
forall (l : (List Int)) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext ≠ (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
|--
  EX headv : Int, EX qheadnext_2 : Int, EX l0 : (List Int),
  “ (qheadnext ≠ (0 : Int)) ” &&
  “ (l = (headv :: l0)) ”
  &&  ((&((qheadnext # "list")  ->ₛ "prev")) # Ptr |-> (qhead))
  ** ((&((qheadnext # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qheadnext # "list")  ->ₛ "next")) # Ptr |-> (qheadnext_2))
  ** (dllseg qheadnext_2 (0 : Int) qheadnext qtail l0)
)

noncomputable def dequeue_return_wit_1 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)

noncomputable def dequeue_return_wit_2 : Prop :=
  (
forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (l = (headv :: l0))) ,
  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (headv :: l0))) ,
  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_2_split_goal_spatial : Prop :=
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (headv :: l0))) ,
  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (headv))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 : Prop :=
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) ,
  ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (x))
  ** ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&((qhead # "list")  ->ₛ "next")) # Ptr |-> (qheadnext))
  ** ((&((qhead # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((qhead # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&((q # "queue")  ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&((q # "queue")  ->ₛ "tail")) # Ptr |-> (qtail))


structure VC_Correct : Type where
  proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1
  proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2
  proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3
  proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1
  proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1
  proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2
  proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1
  proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1
  proof_of_enqueue_entail_wit_2 : enqueue_entail_wit_2
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1
  proof_of_enqueue_return_wit_2 : enqueue_return_wit_2
  proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1
  proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1
  proof_of_dequeue_return_wit_2 : dequeue_return_wit_2

end SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal
