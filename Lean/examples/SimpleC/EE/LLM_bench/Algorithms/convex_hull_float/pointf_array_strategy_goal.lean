import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib

local instance pointf_arrayStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def pointf_array_strategy20 : Prop :=
  forall (i : Int) (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) a))
    |--
    (
    TT &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) a))
    ) ** (
    ALL vx : fp32, ALL vy : fp32, 
(
      TT &&
      emp **
      ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk vx vy)))) -* (
      TT &&
      emp **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> (vx))) **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy25 : Prop :=
  forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk (pointf_get_x (Znth i l __default_PointF)) (pointf_get_y (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy26 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk (pointf_get_x (Znth (i - x) l __default_PointF)) (pointf_get_y (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy34 : Prop :=
  forall (vx : fp32) (vy : fp32) (p : Int),
    TT &&
    emp **
    ((&( ((p)) # "PointF" ->ₛ "x") # Float |-> (vx))) **
    ((&( ((p)) # "PointF" ->ₛ "y") # Float |-> (vy)))
    |--
    (
    TT &&
    emp **
    ((store_pointf p (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy35 : Prop :=
  forall (vy : fp32) (vx : fp32) (p : Int),
    TT &&
    emp **
    ((&( ((p)) # "PointF" ->ₛ "y") # Float |-> (vy))) **
    ((&( ((p)) # "PointF" ->ₛ "x") # Float |-> (vx)))
    |--
    (
    TT &&
    emp **
    ((store_pointf p (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy19 : Prop :=
  forall (vx : fp32) (vy : fp32) (p : Int) (i : Int),
    TT &&
    emp **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> (vx))) **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> (vy)))
    |--
    (
    TT &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy1 : Prop :=
  forall (i : Int) (n : Int) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL v : PointF, ALL __default_PointF : PointF, 
(
      TT &&
      (“ (v = (Znth i l __default_PointF)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) v)))
      )

noncomputable def pointf_array_strategy4 : Prop :=
  forall (p : Int) (l1 : (@List PointF)) (n : Int),
    TT &&
    emp **
    ((PointFArray.full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List PointF), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.full p n l2)))
      )

noncomputable def pointf_array_strategy5 : Prop :=
  forall (p : Int) (v : Int) (l : (@List PointF)) (n : Int) (i : Int),
    TT &&
    emp **
    ((PointFArray.missing_i p i v n l))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((PointFArray.missing_i p i v n l)))
    )

noncomputable def pointf_array_strategy6 : Prop :=
  forall (p : Int) (y : Int) (l1 : (@List PointF)) (x : Int),
    TT &&
    emp **
    ((PointFArray.seg p x y l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List PointF), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x y l2)))
      )

noncomputable def pointf_array_strategy7 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL v : PointF, ALL __default_PointF : PointF, 
(
      TT &&
      (“ (v = (Znth (i - x) l __default_PointF)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) v)))
      )

noncomputable def pointf_array_strategy8 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (l1 : (@List PointF)) (p : Int) (l2 : (@List PointF)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x y l1)) **
    ((PointFArray.seg p y z l2))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l3 : (@List PointF), 
(
      TT &&
      (“ (l3 = (@List.append PointF l1 l2)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x z l3)))
      )

noncomputable def pointf_array_strategy9 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (p : Int) (l3 : (@List PointF)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x z l3))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (@List PointF), ALL l2 : (@List PointF), 
(
      TT &&
      (“ (l3 = (@List.append PointF l1 l2)) ”) &&
      (“ ((@Zlength PointF l1) = (y - x)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x y l1)) **
      ((PointFArray.seg p y z l2)))
      )

noncomputable def pointf_array_strategy10 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (@List PointF), ALL p : Int, ALL x : Int, 
(
    TT &&
    (“ (l = (@List.nil PointF)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((PointFArray.seg p x x l)))
    )

noncomputable def pointf_array_strategy13 : Prop :=
  forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((PointFArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( (((p + (0 : Int) * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |->_)) **
    ((&( (((p + (0 : Int) * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |->_)))
    )

noncomputable def pointf_array_strategy15 : Prop :=
  forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((PointFArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( (((p + x * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |->_)) **
    ((&( (((p + x * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |->_)))
    )

noncomputable def pointf_array_strategy29 : Prop :=
  forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL b : PointF, 
(
      TT &&
      (“ (a = b) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf p b)))
      )

noncomputable def pointf_array_strategy28 : Prop :=
  forall (n : Int) (m : Int) (p : Int),
    TT &&
    (“ (n = m) ”) &&
    emp **
    ((PointFArray.undef_full p n))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((PointFArray.undef_full p m)))
    )

noncomputable def pointf_array_strategy2 : Prop :=
  forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (Znth i l __default_PointF))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy11 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) (Znth (i - x) l __default_PointF))) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy17 : Prop :=
  forall (x : Int) (z : Int) (y : Int) (a : PointF) (p : Int),
    TT &&
    (“ (y = (x + (1 : Int))) ”) &&
    (“ (x < z) ”) &&
    emp **
    ((store_pointf (p + x * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) a)) **
    ((PointFArray.undef_seg p y z))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p x z))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy18 : Prop :=
  forall (x : Int) (y : Int) (l : (@List PointF)) (p : Int) (a : PointF),
    TT &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x y l)) **
    ((store_pointf (p + y * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) a))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x (y + (1 : Int)) (@List.append PointF l (@List.cons PointF a (@List.nil PointF)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy14 : Prop :=
  forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((PointFArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((&( (((p + (0 : Int) * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |->_)) **
    ((PointFArray.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( (((p + (0 : Int) * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |->_)))
    )

noncomputable def pointf_array_strategy16 : Prop :=
  forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((PointFArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((&( (((p + x * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |->_)) **
    ((PointFArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( (((p + x * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |->_)))
    )

noncomputable def pointf_array_strategy30 : Prop :=
  forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp **
    ((&( ((p)) # "PointF" ->ₛ "y") # Float |-> ((pointf_get_y a))))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x a)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( ((p)) # "PointF" ->ₛ "x") # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy31 : Prop :=
  forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp **
    ((&( ((p)) # "PointF" ->ₛ "x") # Float |-> ((pointf_get_x a))))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y a)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( ((p)) # "PointF" ->ₛ "y") # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy21 : Prop :=
  forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> ((pointf_get_y (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x (Znth i l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy22 : Prop :=
  forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> ((pointf_get_x (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y (Znth i l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy23 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> ((pointf_get_y (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x (Znth (i - x) l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy24 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "x") # Float |-> ((pointf_get_x (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y (Znth (i - x) l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( (((p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))))) # "PointF" ->ₛ "y") # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy3 : Prop :=
  forall (i : Int) (n : Int) (v : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) v)) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n (@replace_Znth PointF i v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy12 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (v : PointF) (p : Int) (l : (@List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (CNotationContext.sizeof_front_end_type (FET_struct "PointF"))) v)) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y (@replace_Znth PointF (i - x) v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure pointf_array_Strategy_Correct : Type where
  pointf_array_strategy20_correctness : pointf_array_strategy20
  pointf_array_strategy25_correctness : pointf_array_strategy25
  pointf_array_strategy26_correctness : pointf_array_strategy26
  pointf_array_strategy34_correctness : pointf_array_strategy34
  pointf_array_strategy35_correctness : pointf_array_strategy35
  pointf_array_strategy19_correctness : pointf_array_strategy19
  pointf_array_strategy1_correctness : pointf_array_strategy1
  pointf_array_strategy4_correctness : pointf_array_strategy4
  pointf_array_strategy5_correctness : pointf_array_strategy5
  pointf_array_strategy6_correctness : pointf_array_strategy6
  pointf_array_strategy7_correctness : pointf_array_strategy7
  pointf_array_strategy8_correctness : pointf_array_strategy8
  pointf_array_strategy9_correctness : pointf_array_strategy9
  pointf_array_strategy10_correctness : pointf_array_strategy10
  pointf_array_strategy13_correctness : pointf_array_strategy13
  pointf_array_strategy15_correctness : pointf_array_strategy15
  pointf_array_strategy29_correctness : pointf_array_strategy29
  pointf_array_strategy28_correctness : pointf_array_strategy28
  pointf_array_strategy2_correctness : pointf_array_strategy2
  pointf_array_strategy11_correctness : pointf_array_strategy11
  pointf_array_strategy17_correctness : pointf_array_strategy17
  pointf_array_strategy18_correctness : pointf_array_strategy18
  pointf_array_strategy14_correctness : pointf_array_strategy14
  pointf_array_strategy16_correctness : pointf_array_strategy16
  pointf_array_strategy30_correctness : pointf_array_strategy30
  pointf_array_strategy31_correctness : pointf_array_strategy31
  pointf_array_strategy21_correctness : pointf_array_strategy21
  pointf_array_strategy22_correctness : pointf_array_strategy22
  pointf_array_strategy23_correctness : pointf_array_strategy23
  pointf_array_strategy24_correctness : pointf_array_strategy24
  pointf_array_strategy3_correctness : pointf_array_strategy3
  pointf_array_strategy12_correctness : pointf_array_strategy12

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal
