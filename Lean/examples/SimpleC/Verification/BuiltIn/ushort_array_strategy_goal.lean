import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.ushort_array_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance ushort_arrayStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def ushort_array_strategy101 : Prop :=
  forall (l : (@List Int)) (n : Int) (p : Int),
    TT &&
    emp **
    ((ushortArray.full p n l))
    |--
    (
    TT &&
    (“ ((@Zlength Int l) = n) ”) &&
    emp **
    ((ushortArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy102 : Prop :=
  forall (l : (@List Int)) (x : Int) (y : Int) (p : Int),
    TT &&
    emp **
    ((ushortArray.seg p x y l))
    |--
    (
    TT &&
    (“ ((@Zlength Int l) = (y - x)) ”) &&
    emp **
    ((ushortArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy103 : Prop :=
  forall (l : (@List Int)) (x : Int) (y : Int) (p : Int) (i : Int),
    TT &&
    emp **
    ((ushortArray.missing_i p i x y l))
    |--
    (
    TT &&
    (“ ((@Zlength Int l) = (y - x)) ”) &&
    emp **
    ((ushortArray.missing_i p i x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy1 : Prop :=
  forall (i : Int) (n : Int) (p : Int) (l : (@List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((ushortArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (Znth i l (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v))))
      )

noncomputable def ushort_array_strategy4 : Prop :=
  forall (p : Int) (l1 : (@List Int)) (n : Int),
    TT &&
    emp **
    ((ushortArray.full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List Int), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.full p n l2)))
      )

noncomputable def ushort_array_strategy5 : Prop :=
  forall (p : Int) (v : Int) (l : (@List Int)) (n : Int) (i : Int),
    TT &&
    emp **
    ((ushortArray.missing_i p i v n l))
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
    ((ushortArray.missing_i p i v n l)))
    )

noncomputable def ushort_array_strategy6 : Prop :=
  forall (p : Int) (y : Int) (l1 : (@List Int)) (x : Int),
    TT &&
    emp **
    ((ushortArray.seg p x y l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List Int), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.seg p x y l2)))
      )

noncomputable def ushort_array_strategy17 : Prop :=
  forall (i : Int) (n : Int) (p : Int) (l1 : (@List Int)),
    TT &&
    (“ (i = n) ”) &&
    emp **
    ((ushortArray.seg p (0 : Int) i l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List Int), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.full p n l2)))
      )

noncomputable def ushort_array_strategy7 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int) (l : (@List Int)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    ((ushortArray.missing_i p i x y l))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (Znth (i - x) l (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v))))
      )

noncomputable def ushort_array_strategy8 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (l1 : (@List Int)) (p : Int) (l2 : (@List Int)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.seg p x y l1)) **
    ((ushortArray.seg p y z l2))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l3 : (@List Int), 
(
      TT &&
      (“ (l3 = (@List.append Int l1 l2)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.seg p x z l3)))
      )

noncomputable def ushort_array_strategy9 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (p : Int) (l3 : (@List Int)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.seg p x z l3))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (@List Int), ALL l2 : (@List Int), 
(
      TT &&
      (“ (l3 = (@List.append Int l1 l2)) ”) &&
      (“ ((@Zlength Int l1) = (y - x)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.seg p x y l1)) **
      ((ushortArray.seg p y z l2)))
      )

noncomputable def ushort_array_strategy10 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (@List Int), ALL p : Int, ALL x : Int, 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((ushortArray.seg p x x l)))
    )

noncomputable def ushort_array_strategy13 : Prop :=
  forall (n : Int),
    TT &&
    (“ (n = (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l : (@List Int), ALL p : Int, 
(
      TT &&
      (“ (l = (@List.nil Int)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.full p n l)))
      )

noncomputable def ushort_array_strategy104 : Prop :=
  forall (p : Int) (l : (@List Int)) (n : Int),
    TT &&
    emp **
    ((ushortArray.full p n l))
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
    ((ushortArray.undef_full p n)))
    )

noncomputable def ushort_array_strategy2 : Prop :=
  forall (i : Int) (n : Int) (l : (@List Int)) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> ((Znth i l (0 : Int)))))
    |--
    (
    TT &&
    emp **
    ((ushortArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy11 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (l : (@List Int)) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.missing_i p i x y l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> ((Znth (i - x) l (0 : Int)))))
    |--
    (
    TT &&
    emp **
    ((ushortArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy31 : Prop :=
  forall (i : Int) (n : Int) (l : (@List Int)) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> ((@Znth Int i l (0 : Int)))))
    |--
    (
    TT &&
    emp **
    ((ushortArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy3 : Prop :=
  forall (i : Int) (n : Int) (l : (@List Int)) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.full p n (@replace_Znth Int i v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy12 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (l : (@List Int)) (v : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.missing_i p i x y l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.seg p x y (@replace_Znth Int (i - x) v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy14 : Prop :=
  forall (i : Int) (n : Int) (l : (@List Int)) (v : Int) (p : Int),
    TT &&
    (“ (i = n) ”) &&
    emp **
    ((ushortArray.full p n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.full p (n + (1 : Int)) (@List.append Int l (@List.cons Int v (@List.nil Int)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy15 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (l : (@List Int)) (v : Int) (p : Int),
    TT &&
    (“ (i = y) ”) &&
    emp **
    ((ushortArray.seg p x y l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.seg p x (y + (1 : Int)) (@List.append Int l (@List.cons Int v (@List.nil Int)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def ushort_array_strategy16 : Prop :=
  forall (i : Int) (n : Int) (l : (@List Int)) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < i) ”) &&
    emp **
    ((ushortArray.full (p + i * (CNotationContext.sizeof_front_end_type FET_ushort)) n l)) **
    (((p + (i - (1 : Int)) * (CNotationContext.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.full (p + (i - (1 : Int)) * (CNotationContext.sizeof_front_end_type FET_ushort)) (n + (1 : Int)) (@List.cons Int v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure ushort_array_Strategy_Correct : Type where
  ushort_array_strategy101_correctness : ushort_array_strategy101
  ushort_array_strategy102_correctness : ushort_array_strategy102
  ushort_array_strategy103_correctness : ushort_array_strategy103
  ushort_array_strategy1_correctness : ushort_array_strategy1
  ushort_array_strategy4_correctness : ushort_array_strategy4
  ushort_array_strategy5_correctness : ushort_array_strategy5
  ushort_array_strategy6_correctness : ushort_array_strategy6
  ushort_array_strategy17_correctness : ushort_array_strategy17
  ushort_array_strategy7_correctness : ushort_array_strategy7
  ushort_array_strategy8_correctness : ushort_array_strategy8
  ushort_array_strategy9_correctness : ushort_array_strategy9
  ushort_array_strategy10_correctness : ushort_array_strategy10
  ushort_array_strategy13_correctness : ushort_array_strategy13
  ushort_array_strategy104_correctness : ushort_array_strategy104
  ushort_array_strategy2_correctness : ushort_array_strategy2
  ushort_array_strategy11_correctness : ushort_array_strategy11
  ushort_array_strategy31_correctness : ushort_array_strategy31
  ushort_array_strategy3_correctness : ushort_array_strategy3
  ushort_array_strategy12_correctness : ushort_array_strategy12
  ushort_array_strategy14_correctness : ushort_array_strategy14
  ushort_array_strategy15_correctness : ushort_array_strategy15
  ushort_array_strategy16_correctness : ushort_array_strategy16

end SimpleC.Verification.BuiltIn.ushort_array_strategy_goal
