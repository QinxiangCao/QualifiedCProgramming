import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.common_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance commonStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def common_strategy0 : Prop :=
  forall (__builtin_A : Type) (x : __builtin_A),
    TT &&
    (“ (x = x) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy1 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL x : __builtin_A, 
(
    TT &&
    emp) -* (
    TT &&
    (“ (x = x) ”) &&
    emp)
    )

noncomputable def common_strategy6 : Prop :=
  forall (ty : front_end_type) (y : Int) (x : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x)))
    |--
    (
    TT &&
    (“ (should_be_equal x y) ”) &&
    emp **
    ((p # ty |-> (x)))
    ) ** (
(
    TT &&
    (“ (x = y) ”) &&
    emp **
    ((p # ty |-> (y)))) -* (
    TT &&
    emp **
    ((p # ty |-> (y))))
    )

noncomputable def common_strategy19 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (INT_MIN)) ”) &&
    emp **
    ((p # INT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy20 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (INT_MAX)) ”) &&
    emp **
    ((p # INT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy21 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # UINT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy22 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (UINT_MAX)) ”) &&
    emp **
    ((p # UINT |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy36 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (INT64_MIN)) ”) &&
    emp **
    ((p # INT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy37 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # INT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (INT64_MAX)) ”) &&
    emp **
    ((p # INT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy38 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # UINT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy39 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UINT64 |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (UINT64_MAX)) ”) &&
    emp **
    ((p # UINT64 |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy46 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # BOOL |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # BOOL |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy47 : Prop :=
  forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # BOOL |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (1 : Int)) ”) &&
    emp **
    ((p # BOOL |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy3 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL y : __builtin_A, ALL x : __builtin_A, 
(
    TT &&
    (“ (x = y) ” || “ (y = x) ”) &&
    emp) -* (
    TT &&
    (“ (x = y) ” || “ (y = x) ”) &&
    emp)
    )

noncomputable def common_strategy15 : Prop :=
  forall (ty : front_end_type) (ty1 : front_end_type) (x : Int) (y : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x))) **
    ((p # ty1 |-> (y)))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((p # ty |-> (x))) **
    ((p # ty1 |-> (y)))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy16 : Prop :=
  forall (ty : front_end_type) (ty1 : front_end_type) (x : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x))) **
    ((p # ty1 |->_))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((p # ty |-> (x))) **
    ((p # ty1 |->_))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy17 : Prop :=
  forall (ty : front_end_type) (ty1 : front_end_type) (p : Int),
    TT &&
    emp **
    ((p # ty |->_)) **
    ((p # ty1 |->_))
    |--
    (
    TT &&
    (“ (dup_data_at_error_prop SacContext.rules) ”) &&
    emp **
    ((p # ty |->_)) **
    ((p # ty1 |->_))
    ) ** (
(
    TT &&
    emp **
    ((dup_data_at_error SacContext.rules p))) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy12 : Prop :=
  forall (__builtin_A : Type) (b : __builtin_A) (a : __builtin_A),
    TT &&
    (“ (should_be_equal a b) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def common_strategy13 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL __builtin_A : Type, ALL b : __builtin_A, ALL a : __builtin_A, 
(
    TT &&
    emp) -* (
    TT &&
    (“ (should_be_equal a b) ”) &&
    emp)
    )

noncomputable def common_strategy18 : Prop :=
  TT &&
  (“ (dup_data_at_error_prop SacContext.rules) ”) &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
(
  TT &&
  emp) -* (
  TT &&
  emp)
  )

noncomputable def common_strategy7 : Prop :=
  forall (ty : front_end_type) (x : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x)))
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
    ((p # ty |-> (x))))
    )

noncomputable def common_strategy8 : Prop :=
  forall (ty : front_end_type) (x : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x)))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL y : Int, 
(
      TT &&
      (“ (x = y) ”) &&
      emp) -* (
      TT &&
      (“ (x = y) ”) &&
      emp **
      ((p # ty |-> (y))))
      )

noncomputable def common_strategy9 : Prop :=
  forall (ty : front_end_type) (x : Int) (p : Int),
    TT &&
    emp **
    ((p # ty |-> (x)))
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
    ((p # ty |->_)))
    )

noncomputable def common_strategy10 : Prop :=
  forall (ty : front_end_type) (p : Int),
    TT &&
    emp **
    ((p # ty |->_))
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
    ((p # ty |->_)))
    )

noncomputable def common_strategy11 : Prop :=
  forall (ty : front_end_type) (q : Int) (p : Int) (x : Int),
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp **
    ((p # ty |-> (x)))
    |--
    (
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp
    ) ** (
    ALL y : Int, 
(
      TT &&
      (“ (x = y) ”) &&
      emp) -* (
      TT &&
      emp **
      ((q # ty |-> (y))))
      )

noncomputable def common_strategy23 : Prop :=
  forall (n : Int),
    TT &&
    (“ (n > (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL x : Int, 
(
      TT &&
      emp) -* (
      TT &&
      (“ ((unsigned_last_nbits x n) >= (0 : Int)) ”) &&
      emp)
      )

noncomputable def common_strategy14 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL ty : front_end_type, ALL x : Int, ALL p : Int, 
(
    TT &&
    emp **
    ((p # ty |-> (x)))) -* (
    TT &&
    emp **
    ((p # ty |->_)))
    )

structure common_Strategy_Correct : Type where
  common_strategy0_correctness : common_strategy0
  common_strategy1_correctness : common_strategy1
  common_strategy6_correctness : common_strategy6
  common_strategy19_correctness : common_strategy19
  common_strategy20_correctness : common_strategy20
  common_strategy21_correctness : common_strategy21
  common_strategy22_correctness : common_strategy22
  common_strategy36_correctness : common_strategy36
  common_strategy37_correctness : common_strategy37
  common_strategy38_correctness : common_strategy38
  common_strategy39_correctness : common_strategy39
  common_strategy46_correctness : common_strategy46
  common_strategy47_correctness : common_strategy47
  common_strategy3_correctness : common_strategy3
  common_strategy15_correctness : common_strategy15
  common_strategy16_correctness : common_strategy16
  common_strategy17_correctness : common_strategy17
  common_strategy12_correctness : common_strategy12
  common_strategy13_correctness : common_strategy13
  common_strategy18_correctness : common_strategy18
  common_strategy7_correctness : common_strategy7
  common_strategy8_correctness : common_strategy8
  common_strategy9_correctness : common_strategy9
  common_strategy10_correctness : common_strategy10
  common_strategy11_correctness : common_strategy11
  common_strategy23_correctness : common_strategy23
  common_strategy14_correctness : common_strategy14

end SimpleC.EE.QCP_demos_LLM.generated.common_strategy_goal
