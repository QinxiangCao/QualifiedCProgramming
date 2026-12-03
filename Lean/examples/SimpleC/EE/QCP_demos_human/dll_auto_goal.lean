import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.dll_shape_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.dll_auto_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM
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

noncomputable def dll_copy_safety_wit_1 : Prop :=
  forall (x : Int) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dll_copy_safety_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dll_copy_entail_wit_1 : Prop :=
  forall (x : Int) (x_2 : Int) (y : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_prev = (0 : Int))) (PreH4 : (x ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> (retval_prev))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
|--
  EX p_prev : Int, EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev y)
  ** (dlistrep_shape y p_prev)
  ** ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape retval (0 : Int) t_prev retval)

noncomputable def dll_copy_entail_wit_2 : Prop :=
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) (x_2 : Int) (y_2 : Int) (retval_2 : Int) (retval_next_2 : Int) (retval_prev_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (retval_prev_2 = (0 : Int))) (PreH4 : (t ≠ (0 : Int))) (PreH5 : (t_next = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_next = (0 : Int))) (PreH8 : (retval_prev = (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (p ≠ (0 : Int))) ,
  ((&((retval_2 # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((retval_2 # "list")  ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** ((&((retval_2 # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  EX p_prev_2 : Int, EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (t_next_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((retval_2 # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** ((&((retval_2 # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** (dllseg_shape x (0 : Int) p_prev_2 y_2)
  ** (dlistrep_shape y_2 p_prev_2)
  ** ((&((retval_2 # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape y (0 : Int) t_prev_2 retval_2)

noncomputable def dll_copy_return_wit_1 : Prop :=
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p = (0 : Int))) ,
  ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape x (0 : Int))

noncomputable def dll_copy_return_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
|--
  (dlistrep_shape (0 : Int) (0 : Int))
  ** (dlistrep_shape x (0 : Int))

noncomputable def dll_copy_partial_solve_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))

noncomputable def dll_copy_partial_solve_wit_2 : Prop :=
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
|--
  “ (x_2 = x_2) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))

noncomputable def dll_copy_partial_solve_wit_3 : Prop :=
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p ≠ (0 : Int))) ,
  ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&((p # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)

noncomputable def dll_copy_partial_solve_wit_4 : Prop :=
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  “ (x_2 = x_2) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&((p # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)

noncomputable def dll_free_entail_wit_1 : Prop :=
  forall (x : Int) ,
  (dlistrep_shape x (0 : Int))
|--
  EX prev : Int,
  (dlistrep_shape x prev)

noncomputable def dll_free_entail_wit_2 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape y x)
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  EX prev : Int,
  (dlistrep_shape y prev)
  ** ((( &( "y" ) )) # Ptr |->_)

noncomputable def dll_free_return_wit_1 : Prop :=
  forall (prev : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x prev)
|--
  TT && emp 

noncomputable def dll_free_partial_solve_wit_1 : Prop :=
  forall (prev : Int) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x prev)
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> (prev))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))

noncomputable def dll_free_partial_solve_wit_2 : Prop :=
  forall (prev : Int) (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> (prev))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
|--
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> (prev))
  ** (dlistrep_shape y x)

noncomputable def reverse_safety_wit_1 : Prop :=
  forall (p : Int) ,
  ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (dlistrep_shape p (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 : Prop :=
  forall (p : Int) ,
  (dlistrep_shape p (0 : Int))
|--
  (dlistrep_shape (0 : Int) p)
  ** (dlistrep_shape p (0 : Int))

noncomputable def reverse_entail_wit_2 : Prop :=
  forall (v : Int) (w : Int) (x : Int) (y : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&((v # "list")  ->ₛ "next")) # Ptr |-> (w))
  ** (dlistrep_shape y v)
  ** ((&((v # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** ((&((v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dlistrep_shape w v)
  ** ((( &( "t" ) )) # Ptr |-> (y))
|--
  (dlistrep_shape v y)
  ** (dlistrep_shape y v)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def reverse_return_wit_1 : Prop :=
  forall (v : Int) (w : Int) ,
forall (PreH1 : (v = (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
|--
  (dlistrep_shape w (0 : Int))

noncomputable def reverse_partial_solve_wit_1 : Prop :=
  forall (v : Int) (w : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
|--
  EX x : Int, EX y : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&((v # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y v)
  ** ((&((v # "list")  ->ₛ "prev")) # Ptr |-> (w))
  ** ((&((v # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dlistrep_shape w v)

noncomputable def append_safety_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_entail_wit_1 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
|--
  EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (y_2 = t_next) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev x)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_entail_wit_2 : Prop :=
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) ,
  ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_2 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_return_wit_1 : Prop :=
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def append_return_wit_2 : Prop :=
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  (dlistrep_shape x (0 : Int))

noncomputable def append_return_wit_3 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_2 : Prop :=
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_3 : Prop :=
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&((y # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def iter_entail_wit_1 : Prop :=
  forall (l : Int) ,
  (dlistrep_shape l (0 : Int))
|--
  EX p_prev : Int,
  (dllseg_shape l (0 : Int) p_prev l)
  ** (dlistrep_shape l p_prev)

noncomputable def iter_entail_wit_2 : Prop :=
  forall (l : Int) (p_prev : Int) (p : Int) (x : Int) (y : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg_shape l (0 : Int) p_prev p)
|--
  EX p_prev_2 : Int,
  (dllseg_shape l (0 : Int) p_prev_2 y)
  ** (dlistrep_shape y p_prev_2)

noncomputable def iter_return_wit_1 : Prop :=
  forall (l : Int) (p_prev : Int) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) ,
  (dllseg_shape l (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
|--
  (dlistrep_shape l (0 : Int))

noncomputable def iter_partial_solve_wit_1 : Prop :=
  forall (l : Int) (p_prev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  (dllseg_shape l (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
|--
  EX x : Int, EX y : Int,
  “ (p ≠ (0 : Int)) ”
  &&  ((&((p # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y p)
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&((p # "list")  ->ₛ "data")) # Int |-> (x))
  ** (dllseg_shape l (0 : Int) p_prev p)

noncomputable def iter_back_safety_wit_1 : Prop :=
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (head ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def iter_back_entail_wit_1 : Prop :=
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (l ≠ (0 : Int))) (PreH2 : (head ≠ (0 : Int))) ,
  (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  EX v : Int, EX p_prev : Int, EX p_next : Int,
  “ (l ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (head ≠ (0 : Int)) ”
  &&  ((&((l # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((l # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev l)
  ** ((&((l # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next l)

noncomputable def iter_back_entail_wit_2 : Prop :=
  forall (l : Int) (head : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p ≠ head)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (head ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev p)
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
|--
  EX v_2 : Int, EX p_prev_2 : Int, EX p_next_2 : Int,
  “ (p_prev ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (head ≠ (0 : Int)) ”
  &&  ((&((p_prev # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((p_prev # "list")  ->ₛ "prev")) # Ptr |-> (p_prev_2))
  ** (dllseg_shape head (0 : Int) p_prev_2 p_prev)
  ** ((&((p_prev # "list")  ->ₛ "next")) # Ptr |-> (p_next_2))
  ** (dlistrep_shape p_next_2 p_prev)

noncomputable def iter_back_return_wit_1 : Prop :=
  forall (l : Int) (head : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p = head)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (head ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev p)
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
|--
  (dlistrep_shape p (0 : Int))

noncomputable def iter_back_return_wit_2 : Prop :=
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (l = (0 : Int))) (PreH2 : (head ≠ (0 : Int))) ,
  (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  (dlistrep_shape head (0 : Int))

noncomputable def iter_back_2_entail_wit_1 : Prop :=
  forall (head_node : Int) (tail_node : Int) (tail_prev : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head_node ≠ tail_node)) (PreH2 : (head_node ≠ (0 : Int))) (PreH3 : (tail_node ≠ (0 : Int))) ,
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dllseg_shape head_node (0 : Int) tail_prev tail_node)
  ** (dlistrep_shape tail_node tail_prev)
|--
  EX v : Int, EX p_prev : Int, EX p_next : Int,
  “ (tail_node ≠ (0 : Int)) ” &&
  “ (head_node ≠ tail_node) ” &&
  “ (head_node ≠ (0 : Int)) ” &&
  “ (tail_node ≠ (0 : Int)) ”
  &&  ((&((tail_node # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((tail_node # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev tail_node)
  ** ((&((tail_node # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next tail_node)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))

noncomputable def iter_back_2_entail_wit_2 : Prop :=
  forall (head_node : Int) (tail_node : Int) (head : Int) (tail : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p ≠ head_node)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (head_node ≠ tail_node)) (PreH4 : (head_node ≠ (0 : Int))) (PreH5 : (tail_node ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev p)
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
|--
  EX v_2 : Int, EX p_prev_2 : Int, EX p_next_2 : Int,
  “ (p_prev ≠ (0 : Int)) ” &&
  “ (head_node ≠ tail_node) ” &&
  “ (head_node ≠ (0 : Int)) ” &&
  “ (tail_node ≠ (0 : Int)) ”
  &&  ((&((p_prev # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((p_prev # "list")  ->ₛ "prev")) # Ptr |-> (p_prev_2))
  ** (dllseg_shape head_node (0 : Int) p_prev_2 p_prev)
  ** ((&((p_prev # "list")  ->ₛ "next")) # Ptr |-> (p_next_2))
  ** (dlistrep_shape p_next_2 p_prev)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))

noncomputable def iter_back_2_return_wit_1 : Prop :=
  forall (head_node : Int) (tail_node : Int) (head : Int) (tail : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p = head_node)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (head_node ≠ tail_node)) (PreH4 : (head_node ≠ (0 : Int))) (PreH5 : (tail_node ≠ (0 : Int))) ,
  ((&((p # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((p # "list")  ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev p)
  ** ((&((p # "list")  ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
|--
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dlistrep_shape p (0 : Int))

noncomputable def iter_back_2_return_wit_2 : Prop :=
  forall (head_node : Int) (tail_node : Int) (tail_prev : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head_node = tail_node)) (PreH2 : (head_node ≠ (0 : Int))) (PreH3 : (tail_node ≠ (0 : Int))) ,
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dllseg_shape head_node (0 : Int) tail_prev tail_node)
  ** (dlistrep_shape tail_node tail_prev)
|--
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dlistrep_shape tail_node (0 : Int))

noncomputable def multi_merge_safety_wit_1 : Prop :=
  forall (x : Int) (y : Int) (z : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_2 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) ,
  ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_3 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (z))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (y_5))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_4 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (z))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (y_4))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_entail_wit_1 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (y_2 = t_next) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((x # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev x)

noncomputable def multi_merge_entail_wit_2_1 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) (x_6 : Int) (y_6 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&((y_5 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_6 y_5)
  ** ((&((y_5 # "list")  ->ₛ "next")) # Ptr |-> (y_6))
  ** ((&((y_5 # "list")  ->ₛ "data")) # Int |-> (x_6))
  ** ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (u))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_5 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_2 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&((y_4 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_5 y_4)
  ** ((&((y_4 # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((y_4 # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (u))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_4 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_3 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 = (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (u))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_5 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_4 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 = (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (u))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "data")) # Int |-> (v_2))
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_4 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_return_wit_1 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  ((&((retval # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y retval)
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_2 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_3 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  (dlistrep_shape retval y)
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_4 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  (dlistrep_shape retval y)
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_5 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  (dlistrep_shape retval t)
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_6 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
|--
  (dlistrep_shape retval (0 : Int))

noncomputable def multi_merge_partial_solve_wit_1 : Prop :=
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  “ (x = (0 : Int)) ”
  &&  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))

noncomputable def multi_merge_partial_solve_wit_2 : Prop :=
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&((x # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&((x # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&((x # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))

noncomputable def multi_merge_partial_solve_wit_3 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&((y # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_4 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_3 : Int, EX y_3 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&((u # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_5 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) ,
  ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_4 : Int, EX y_4 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ”
  &&  ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_6 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ”
  &&  (dlistrep_shape u t)
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_7 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) ,
  ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_5 : Int, EX y_5 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_5 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_8 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) ,
  ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_4 : Int, EX y_4 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ”
  &&  ((&((z # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_4 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_9 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_6 : Int, EX y_6 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_5 ≠ (0 : Int)) ”
  &&  ((&((y_5 # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_6 y_5)
  ** ((&((y_5 # "list")  ->ₛ "next")) # Ptr |-> (y_6))
  ** ((&((y_5 # "list")  ->ₛ "data")) # Int |-> (x_6))
  ** ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_10 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_5 : Int, EX y_5 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_4 ≠ (0 : Int)) ”
  &&  ((&((y_4 # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_5 y_4)
  ** ((&((y_4 # "list")  ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&((y_4 # "list")  ->ₛ "data")) # Int |-> (x_5))
  ** ((&((z # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** ((&((z # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((z # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (z))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_11 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  ((&((y_2 # "list")  ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&((y_2 # "list")  ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&((y_2 # "list")  ->ₛ "data")) # Int |-> (x_4))
  ** ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z = (0 : Int)) ”
  &&  (dlistrep_shape u y)
  ** (dlistrep_shape y_2 (0 : Int))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_12 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  ((&((u # "list")  ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&((u # "list")  ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&((u # "list")  ->ₛ "data")) # Int |-> (x_3))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z = (0 : Int)) ”
  &&  (dlistrep_shape u y)
  ** (dlistrep_shape y_2 (0 : Int))
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (t))
  ** ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_13 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) ,
  ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ”
  &&  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_14 : Prop :=
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&((retval # "list")  ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y retval)
  ** ((&((retval # "list")  ->ₛ "next")) # Ptr |-> (y))
  ** ((&((retval # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** ((&((t # "list")  ->ₛ "data")) # Int |-> (v))
  ** ((&((t # "list")  ->ₛ "next")) # Ptr |-> (retval))
  ** ((&((t # "list")  ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_rev_safety_wit_1 : Prop :=
  forall (p : Int) (q : Int) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_rev_safety_wit_2 : Prop :=
  forall (p : Int) (q : Int) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_rev_safety_wit_3 : Prop :=
  forall (p : Int) (q : Int) (v : Int) (w : Int) (y : Int) (x : Int) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multi_rev_entail_wit_1 : Prop :=
  forall (p : Int) (q : Int) ,
  (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  (dlistrep_shape (0 : Int) p)
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape (0 : Int) q)
  ** (dlistrep_shape q (0 : Int))

noncomputable def multi_rev_entail_wit_2_1 : Prop :=
  forall (v : Int) (w : Int) (y : Int) (x : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&((v # "list")  ->ₛ "next")) # Ptr |-> (w))
  ** (dlistrep_shape y_2 v)
  ** ((&((v # "list")  ->ₛ "prev")) # Ptr |-> (y_2))
  ** ((&((v # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |-> (y_2))
|--
  (dlistrep_shape v y_2)
  ** (dlistrep_shape y_2 v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def multi_rev_entail_wit_2_2 : Prop :=
  forall (v : Int) (w : Int) (y : Int) (x : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) ,
  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (x))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (y_2))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** ((( &( "t" ) )) # Ptr |-> (y_2))
|--
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape y y_2)
  ** (dlistrep_shape y_2 y)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def multi_rev_return_wit_1 : Prop :=
  forall (v : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
|--
  (dlistrep_shape retval (0 : Int))

noncomputable def multi_rev_partial_solve_wit_1 : Prop :=
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&((v # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 v)
  ** ((&((v # "list")  ->ₛ "prev")) # Ptr |-> (w))
  ** ((&((v # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)

noncomputable def multi_rev_partial_solve_wit_2 : Prop :=
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (v = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&((y # "list")  ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 y)
  ** ((&((y # "list")  ->ₛ "prev")) # Ptr |-> (x))
  ** ((&((y # "list")  ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)

noncomputable def multi_rev_partial_solve_wit_3 : Prop :=
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y = (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  “ (v = (0 : Int)) ” &&
  “ (y = (0 : Int)) ”
  &&  (dlistrep_shape w (0 : Int))
  ** (dlistrep_shape x (0 : Int))


structure VC_Correct : Type where
  proof_of_dll_copy_safety_wit_1 : dll_copy_safety_wit_1
  proof_of_dll_copy_safety_wit_2 : dll_copy_safety_wit_2
  proof_of_dll_copy_entail_wit_1 : dll_copy_entail_wit_1
  proof_of_dll_copy_entail_wit_2 : dll_copy_entail_wit_2
  proof_of_dll_copy_return_wit_1 : dll_copy_return_wit_1
  proof_of_dll_copy_return_wit_2 : dll_copy_return_wit_2
  proof_of_dll_copy_partial_solve_wit_1 : dll_copy_partial_solve_wit_1
  proof_of_dll_copy_partial_solve_wit_2 : dll_copy_partial_solve_wit_2
  proof_of_dll_copy_partial_solve_wit_3 : dll_copy_partial_solve_wit_3
  proof_of_dll_copy_partial_solve_wit_4 : dll_copy_partial_solve_wit_4
  proof_of_dll_free_entail_wit_1 : dll_free_entail_wit_1
  proof_of_dll_free_entail_wit_2 : dll_free_entail_wit_2
  proof_of_dll_free_return_wit_1 : dll_free_return_wit_1
  proof_of_dll_free_partial_solve_wit_1 : dll_free_partial_solve_wit_1
  proof_of_dll_free_partial_solve_wit_2 : dll_free_partial_solve_wit_2
  proof_of_reverse_safety_wit_1 : reverse_safety_wit_1
  proof_of_reverse_entail_wit_1 : reverse_entail_wit_1
  proof_of_reverse_entail_wit_2 : reverse_entail_wit_2
  proof_of_reverse_return_wit_1 : reverse_return_wit_1
  proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1
  proof_of_append_safety_wit_1 : append_safety_wit_1
  proof_of_append_entail_wit_1 : append_entail_wit_1
  proof_of_append_entail_wit_2 : append_entail_wit_2
  proof_of_append_return_wit_1 : append_return_wit_1
  proof_of_append_return_wit_2 : append_return_wit_2
  proof_of_append_return_wit_3 : append_return_wit_3
  proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1
  proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2
  proof_of_append_partial_solve_wit_3 : append_partial_solve_wit_3
  proof_of_iter_entail_wit_1 : iter_entail_wit_1
  proof_of_iter_entail_wit_2 : iter_entail_wit_2
  proof_of_iter_return_wit_1 : iter_return_wit_1
  proof_of_iter_partial_solve_wit_1 : iter_partial_solve_wit_1
  proof_of_iter_back_safety_wit_1 : iter_back_safety_wit_1
  proof_of_iter_back_entail_wit_1 : iter_back_entail_wit_1
  proof_of_iter_back_entail_wit_2 : iter_back_entail_wit_2
  proof_of_iter_back_return_wit_1 : iter_back_return_wit_1
  proof_of_iter_back_return_wit_2 : iter_back_return_wit_2
  proof_of_iter_back_2_entail_wit_1 : iter_back_2_entail_wit_1
  proof_of_iter_back_2_entail_wit_2 : iter_back_2_entail_wit_2
  proof_of_iter_back_2_return_wit_1 : iter_back_2_return_wit_1
  proof_of_iter_back_2_return_wit_2 : iter_back_2_return_wit_2
  proof_of_multi_merge_safety_wit_1 : multi_merge_safety_wit_1
  proof_of_multi_merge_safety_wit_2 : multi_merge_safety_wit_2
  proof_of_multi_merge_safety_wit_3 : multi_merge_safety_wit_3
  proof_of_multi_merge_safety_wit_4 : multi_merge_safety_wit_4
  proof_of_multi_merge_entail_wit_1 : multi_merge_entail_wit_1
  proof_of_multi_merge_entail_wit_2_1 : multi_merge_entail_wit_2_1
  proof_of_multi_merge_entail_wit_2_2 : multi_merge_entail_wit_2_2
  proof_of_multi_merge_entail_wit_2_3 : multi_merge_entail_wit_2_3
  proof_of_multi_merge_entail_wit_2_4 : multi_merge_entail_wit_2_4
  proof_of_multi_merge_return_wit_1 : multi_merge_return_wit_1
  proof_of_multi_merge_return_wit_2 : multi_merge_return_wit_2
  proof_of_multi_merge_return_wit_3 : multi_merge_return_wit_3
  proof_of_multi_merge_return_wit_4 : multi_merge_return_wit_4
  proof_of_multi_merge_return_wit_5 : multi_merge_return_wit_5
  proof_of_multi_merge_return_wit_6 : multi_merge_return_wit_6
  proof_of_multi_merge_partial_solve_wit_1 : multi_merge_partial_solve_wit_1
  proof_of_multi_merge_partial_solve_wit_2 : multi_merge_partial_solve_wit_2
  proof_of_multi_merge_partial_solve_wit_3 : multi_merge_partial_solve_wit_3
  proof_of_multi_merge_partial_solve_wit_4 : multi_merge_partial_solve_wit_4
  proof_of_multi_merge_partial_solve_wit_5 : multi_merge_partial_solve_wit_5
  proof_of_multi_merge_partial_solve_wit_6 : multi_merge_partial_solve_wit_6
  proof_of_multi_merge_partial_solve_wit_7 : multi_merge_partial_solve_wit_7
  proof_of_multi_merge_partial_solve_wit_8 : multi_merge_partial_solve_wit_8
  proof_of_multi_merge_partial_solve_wit_9 : multi_merge_partial_solve_wit_9
  proof_of_multi_merge_partial_solve_wit_10 : multi_merge_partial_solve_wit_10
  proof_of_multi_merge_partial_solve_wit_11 : multi_merge_partial_solve_wit_11
  proof_of_multi_merge_partial_solve_wit_12 : multi_merge_partial_solve_wit_12
  proof_of_multi_merge_partial_solve_wit_13 : multi_merge_partial_solve_wit_13
  proof_of_multi_merge_partial_solve_wit_14 : multi_merge_partial_solve_wit_14
  proof_of_multi_rev_safety_wit_1 : multi_rev_safety_wit_1
  proof_of_multi_rev_safety_wit_2 : multi_rev_safety_wit_2
  proof_of_multi_rev_safety_wit_3 : multi_rev_safety_wit_3
  proof_of_multi_rev_entail_wit_1 : multi_rev_entail_wit_1
  proof_of_multi_rev_entail_wit_2_1 : multi_rev_entail_wit_2_1
  proof_of_multi_rev_entail_wit_2_2 : multi_rev_entail_wit_2_2
  proof_of_multi_rev_return_wit_1 : multi_rev_return_wit_1
  proof_of_multi_rev_partial_solve_wit_1 : multi_rev_partial_solve_wit_1
  proof_of_multi_rev_partial_solve_wit_2 : multi_rev_partial_solve_wit_2
  proof_of_multi_rev_partial_solve_wit_3 : multi_rev_partial_solve_wit_3

end SimpleC.EE.QCP_demos_human.dll_auto_goal
