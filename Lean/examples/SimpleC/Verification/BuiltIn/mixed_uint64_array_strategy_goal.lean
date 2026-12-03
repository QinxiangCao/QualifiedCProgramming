import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance mixed_uint64_arrayStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def mixed_uint64_array_strategy101 : Prop :=
  forall (l : (@List (@Option Int))) (n : Int) (p : Int),
    TT &&
    emp **
    ((uint64Array.mixed_full p n l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = n) ”) &&
    emp **
    ((uint64Array.mixed_full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy102 : Prop :=
  forall (l : (@List (@Option Int))) (x : Int) (y : Int) (p : Int),
    TT &&
    emp **
    ((uint64Array.mixed_seg p x y l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = (y - x)) ”) &&
    emp **
    ((uint64Array.mixed_seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy103 : Prop :=
  forall (l : (@List (@Option Int))) (x : Int) (y : Int) (p : Int) (i : Int),
    TT &&
    emp **
    ((uint64Array.mixed_missing_i p i x y l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = (y - x)) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy1 : Prop :=
  forall (i : Int) (n : Int) (p : Int) (l : (@List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.mixed_full p n l))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_missing_i p i (0 : Int) n l))
    ) ** (
    ALL v : Int, ALL v1 : Int, ALL __default_app1_Z : (@Option Int), 
(
      TT &&
      (“ ((Znth i l __default_app1_Z) = (@Option.some Int v1)) ”) &&
      (“ (v = v1) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v))))
      )

noncomputable def mixed_uint64_array_strategy4 : Prop :=
  forall (p : Int) (l1 : (@List (@Option Int))) (n : Int),
    TT &&
    emp **
    ((uint64Array.mixed_full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List (@Option Int)), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((uint64Array.mixed_full p n l2)))
      )

noncomputable def mixed_uint64_array_strategy5 : Prop :=
  forall (p : Int) (v : Int) (l : (@List (@Option Int))) (n : Int) (i : Int),
    TT &&
    emp **
    ((uint64Array.mixed_missing_i p i v n l))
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
    ((uint64Array.mixed_missing_i p i v n l)))
    )

noncomputable def mixed_uint64_array_strategy6 : Prop :=
  forall (p : Int) (y : Int) (l1 : (@List (@Option Int))) (x : Int),
    TT &&
    emp **
    ((uint64Array.mixed_seg p x y l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (@List (@Option Int)), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((uint64Array.mixed_seg p x y l2)))
      )

noncomputable def mixed_uint64_array_strategy7 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int) (l : (@List (@Option Int))),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.mixed_seg p x y l))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_missing_i p i x y l))
    ) ** (
    ALL v : Int, ALL v1 : Int, ALL __default_app1_Z : (@Option Int), 
(
      TT &&
      (“ ((@Option.some Int v1) = (Znth (i - x) l __default_app1_Z)) ”) &&
      (“ (v = v1) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v))))
      )

noncomputable def mixed_uint64_array_strategy8 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (l1 : (@List (@Option Int))) (p : Int) (l2 : (@List (@Option Int))),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((uint64Array.mixed_seg p x y l1)) **
    ((uint64Array.mixed_seg p y z l2))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l3 : (@List (@Option Int)), 
(
      TT &&
      (“ (l3 = (@List.append (@Option Int) l1 l2)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((uint64Array.mixed_seg p x z l3)))
      )

noncomputable def mixed_uint64_array_strategy9 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (p : Int) (l3 : (@List (@Option Int))),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((uint64Array.mixed_seg p x z l3))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (@List (@Option Int)), ALL l2 : (@List (@Option Int)), 
(
      TT &&
      (“ (l3 = (@List.append (@Option Int) l1 l2)) ”) &&
      (“ ((@Zlength (@Option Int) l1) = (y - x)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((uint64Array.mixed_seg p x y l1)) **
      ((uint64Array.mixed_seg p y z l2)))
      )

noncomputable def mixed_uint64_array_strategy10 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (@List (@Option Int)), ALL p : Int, ALL x : Int, 
(
    TT &&
    (“ (l = (@List.nil (@Option Int))) ”) &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.mixed_seg p x x l)))
    )

noncomputable def mixed_uint64_array_strategy13 : Prop :=
  forall (i : Int) (n : Int) (p : Int) (l : (@List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.mixed_full p n l))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_missing_i p i (0 : Int) n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_)))
    )

noncomputable def mixed_uint64_array_strategy104 : Prop :=
  forall (p : Int) (l : (@List (@Option Int))) (n : Int),
    TT &&
    emp **
    ((uint64Array.mixed_full p n l))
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
    ((uint64Array.undef_full p n)))
    )

noncomputable def mixed_uint64_array_strategy2 : Prop :=
  forall (v : Int) (l : (@List (@Option Int))) (i : Int) (__default_app1_Z : (@Option Int)) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((@Option.some Int v) = (Znth i l __default_app1_Z)) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy11 : Prop :=
  forall (v : Int) (l : (@List (@Option Int))) (x : Int) (i : Int) (__default_app1_Z : (@Option Int)) (y : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    (“ ((@Option.some Int v) = (Znth (i - x) l __default_app1_Z)) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i x y l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy3 : Prop :=
  forall (i : Int) (n : Int) (l : (@List (@Option Int))) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_full p n (@replace_Znth (@Option Int) i (@Option.some Int v) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy14 : Prop :=
  forall (i : Int) (n : Int) (l : (@List (@Option Int))) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_full p n (@replace_Znth (@Option Int) i (@Option.none Int) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy12 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (l : (@List (@Option Int))) (v : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.mixed_missing_i p i x y l)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_seg p x y (@replace_Znth (@Option Int) (i - x) (@Option.some Int v) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy15 : Prop :=
  forall (i : Int) (n : Int) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i (0 : Int) n)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_full p n (@replace_Znth (@Option Int) i (@Option.some Int v) (@repeat_Z (@Option Int) (@Option.none Int) n))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_uint64_array_strategy16 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (v : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i x y)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v)))
    |--
    (
    TT &&
    emp **
    ((uint64Array.mixed_seg p x y (@replace_Znth (@Option Int) (i - x) (@Option.some Int v) (@repeat_Z (@Option Int) (@Option.none Int) (y - x)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure mixed_uint64_array_Strategy_Correct : Type where
  mixed_uint64_array_strategy101_correctness : mixed_uint64_array_strategy101
  mixed_uint64_array_strategy102_correctness : mixed_uint64_array_strategy102
  mixed_uint64_array_strategy103_correctness : mixed_uint64_array_strategy103
  mixed_uint64_array_strategy1_correctness : mixed_uint64_array_strategy1
  mixed_uint64_array_strategy4_correctness : mixed_uint64_array_strategy4
  mixed_uint64_array_strategy5_correctness : mixed_uint64_array_strategy5
  mixed_uint64_array_strategy6_correctness : mixed_uint64_array_strategy6
  mixed_uint64_array_strategy7_correctness : mixed_uint64_array_strategy7
  mixed_uint64_array_strategy8_correctness : mixed_uint64_array_strategy8
  mixed_uint64_array_strategy9_correctness : mixed_uint64_array_strategy9
  mixed_uint64_array_strategy10_correctness : mixed_uint64_array_strategy10
  mixed_uint64_array_strategy13_correctness : mixed_uint64_array_strategy13
  mixed_uint64_array_strategy104_correctness : mixed_uint64_array_strategy104
  mixed_uint64_array_strategy2_correctness : mixed_uint64_array_strategy2
  mixed_uint64_array_strategy11_correctness : mixed_uint64_array_strategy11
  mixed_uint64_array_strategy3_correctness : mixed_uint64_array_strategy3
  mixed_uint64_array_strategy14_correctness : mixed_uint64_array_strategy14
  mixed_uint64_array_strategy12_correctness : mixed_uint64_array_strategy12
  mixed_uint64_array_strategy15_correctness : mixed_uint64_array_strategy15
  mixed_uint64_array_strategy16_correctness : mixed_uint64_array_strategy16

end SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal
