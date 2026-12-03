import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance pos_int_pairStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def pos_int_pair_strategy0 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_y_only p x y))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = x) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( ((p)) # "int_pair" ->ₛ "a") # INT |-> (v))))
      )

noncomputable def pos_int_pair_strategy1 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_x_only p x y))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = y) ”) &&
      emp) -* (
      TT &&
      emp **
      ((&( ((p)) # "int_pair" ->ₛ "b") # INT |-> (v))))
      )

noncomputable def pos_int_pair_strategy2 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_y_only p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "a") # INT |->_)))
    )

noncomputable def pos_int_pair_strategy3 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_x_only p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "b") # INT |->_)))
    )

noncomputable def pos_int_pair_strategy4 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "a") # INT |-> (x))) **
    ((store_pos_int_pair_y_only p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy6 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "b") # INT |-> (y))) **
    ((store_pos_int_pair_x_only p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy8 : Prop :=
  forall (y : Int) (x : Int) (p : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    (“ (y >= (0 : Int)) ”) &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "a") # INT |-> (x))) **
    ((&( ((p)) # "int_pair" ->ₛ "b") # INT |-> (y)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy9 : Prop :=
  forall (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    (“ (y >= (0 : Int)) ”) &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "a") # INT |-> (x))) **
    ((&( ((p)) # "int_pair" ->ₛ "b") # INT |-> (y)))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy10 : Prop :=
  forall (x : Int) (p : Int) (y : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy11 : Prop :=
  forall (y : Int) (p : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (y >= (0 : Int)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy12 : Prop :=
  forall (x : Int) (p : Int) (y : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x <= (INT_MAX)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy13 : Prop :=
  forall (y : Int) (p : Int) (x : Int),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (y <= (INT_MAX)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy5 : Prop :=
  forall (x : Int) (p : Int) (y : Int) (x0 : Int),
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "a") # INT |-> (x))) **
    ((store_pos_int_pair_y_only p x0 y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pos_int_pair_strategy7 : Prop :=
  forall (y : Int) (p : Int) (y0 : Int) (x : Int),
    TT &&
    (“ (y >= (0 : Int)) ”) &&
    emp **
    ((&( ((p)) # "int_pair" ->ₛ "b") # INT |-> (y))) **
    ((store_pos_int_pair_x_only p x y0))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure pos_int_pair_Strategy_Correct : Type where
  pos_int_pair_strategy0_correctness : pos_int_pair_strategy0
  pos_int_pair_strategy1_correctness : pos_int_pair_strategy1
  pos_int_pair_strategy2_correctness : pos_int_pair_strategy2
  pos_int_pair_strategy3_correctness : pos_int_pair_strategy3
  pos_int_pair_strategy4_correctness : pos_int_pair_strategy4
  pos_int_pair_strategy6_correctness : pos_int_pair_strategy6
  pos_int_pair_strategy8_correctness : pos_int_pair_strategy8
  pos_int_pair_strategy9_correctness : pos_int_pair_strategy9
  pos_int_pair_strategy10_correctness : pos_int_pair_strategy10
  pos_int_pair_strategy11_correctness : pos_int_pair_strategy11
  pos_int_pair_strategy12_correctness : pos_int_pair_strategy12
  pos_int_pair_strategy13_correctness : pos_int_pair_strategy13
  pos_int_pair_strategy5_correctness : pos_int_pair_strategy5
  pos_int_pair_strategy7_correctness : pos_int_pair_strategy7

end SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal
