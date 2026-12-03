import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.graph_matrix_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance graph_matrixStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def graph_matrix_strategy2 : Prop :=
  forall (j : Int) (n : Int) (i : Int) (size : Int) (rows : (@List (@List Int))) (model : ((@List (@List Int)) -> Prop)) (__default_app1_Z : (@List Int)) (p : Int),
    TT &&
    (“ (n = size) ”) &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < n) ”) &&
    emp **
    ((GraphMatrixFlat.store_graph size model p rows))
    |--
    (
    TT &&
    (“ (model rows) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n n rows)) **
    ((intArray.missing_i (p + (i * n) * (CNotationContext.sizeof_front_end_type FET_int)) j (0 : Int) n (Znth i rows __default_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + ((i * n) + j) * (CNotationContext.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def graph_matrix_strategy3 : Prop :=
  forall (n : Int) (size : Int) (rows : (@List (@List Int))) (model : ((@List (@List Int)) -> Prop)) (p : Int),
    TT &&
    (“ (model rows) ”) &&
    (“ (n = size) ”) &&
    emp **
    ((intArray2.full p n n rows))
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
    ((GraphMatrixFlat.store_graph size model p rows)))
    )

noncomputable def graph_matrix_strategy4 : Prop :=
  forall (j : Int) (size : Int) (i : Int) (w : Int) (rows : (@List (@List Int))) (model : ((@List (@List Int)) -> Prop)) (__default_app1_Z : (@List Int)) (p : Int),
    TT &&
    (“ (w = size) ”) &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < size) ”) &&
    emp **
    ((GraphMatrixFlat.store_graph size model p rows))
    |--
    (
    TT &&
    (“ (model rows) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) size size rows)) **
    ((intArray.missing_i (p + i * ((CNotationContext.sizeof_front_end_type FET_int) * w)) j (0 : Int) size (Znth i rows __default_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + i * ((CNotationContext.sizeof_front_end_type FET_int) * w)) + j * (CNotationContext.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def graph_matrix_strategy6 : Prop :=
  forall (n : Int) (size : Int) (rows : (@List (@List Int))) (model : ((@List (@List Int)) -> Prop)) (p : Int),
    TT &&
    (“ (model rows) ”) &&
    (“ (n = size) ”) &&
    emp **
    ((intPtrArray2.full p n rows))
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
    ((GraphMatrixPtr.store_graph size model p rows)))
    )

noncomputable def graph_matrix_strategy7 : Prop :=
  forall (i : Int) (size : Int) (model : ((@List (@List Int)) -> Prop)) (rows : (@List (@List Int))) (__default_app1_Z : (@List Int)) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    emp **
    ((GraphMatrixPtr.store_graph size model p rows))
    |--
    EX row_ptr : Int, 
      (
      TT &&
      (“ (model rows) ”) &&
      emp **
      ((intPtrArray2.missing_i p size i row_ptr rows)) **
      ((intArray.full row_ptr (@Zlength Int (Znth i rows __default_app1_Z)) (Znth i rows __default_app1_Z)))
      ) ** (
      ALL v : Int, 
(
        TT &&
        (“ (v = row_ptr) ”) &&
        emp) -* (
        TT &&
        emp **
        (((p + i * (CNotationContext.sizeof_front_end_type FET_ptr)) # PTR |-> (v))))
        )

noncomputable def graph_matrix_strategy8 : Prop :=
  forall (read_ptr : Int) (row_ptr : Int) (model : ((@List (@List Int)) -> Prop)) (size : Int) (rows : (@List (@List Int))) (i : Int) (__default_app1_Z : (@List Int)) (j : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < (@Zlength Int (Znth i rows __default_app1_Z))) ”) &&
    (“ (read_ptr = row_ptr) ”) &&
    emp **
    ((GraphMatrixPtr.row_rep size model p i row_ptr rows))
    |--
    (
    TT &&
    (“ (model rows) ”) &&
    emp **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ptr)) # PTR |-> (row_ptr))) **
    ((intArray.missing_i row_ptr j (0 : Int) (@Zlength Int (Znth i rows __default_app1_Z)) (Znth i rows __default_app1_Z))) **
    ((intPtrArray2.missing_i p size i row_ptr rows))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((read_ptr + j * (CNotationContext.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def graph_matrix_strategy9 : Prop :=
  forall (i : Int) (size : Int) (model : ((@List (@List Int)) -> Prop)) (rows : (@List (@List Int))) (__default_app1_Z : (@List Int)) (p : Int) (row_ptr : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    emp **
    ((GraphMatrixPtr.row_rep size model p i row_ptr rows))
    |--
    (
    TT &&
    (“ (model rows) ”) &&
    emp **
    ((intArray.full row_ptr (@Zlength Int (Znth i rows __default_app1_Z)) (Znth i rows __default_app1_Z))) **
    ((intPtrArray2.missing_i p size i row_ptr rows))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = row_ptr) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (CNotationContext.sizeof_front_end_type FET_ptr)) # PTR |-> (v))))
      )

noncomputable def graph_matrix_strategy10 : Prop :=
  forall (i : Int) (size : Int) (model : ((@List (@List Int)) -> Prop)) (rows : (@List (@List Int))) (__default_app1_Z : (@List Int)) (p : Int) (row_ptr : Int),
    TT &&
    (“ (model rows) ”) &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    emp **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_ptr)) # PTR |-> (row_ptr))) **
    ((intArray.full row_ptr (@Zlength Int (Znth i rows __default_app1_Z)) (Znth i rows __default_app1_Z))) **
    ((intPtrArray2.missing_i p size i row_ptr rows))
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
    ((GraphMatrixPtr.row_rep size model p i row_ptr rows)))
    )

noncomputable def graph_matrix_strategy11 : Prop :=
  forall (i : Int) (size : Int) (p : Int) (row_ptr : Int) (rows : (@List (@List Int))) (model : ((@List (@List Int)) -> Prop)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < size) ”) &&
    emp **
    ((GraphMatrixPtr.row_rep size model p i row_ptr rows))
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
    ((GraphMatrixPtr.store_graph size model p rows)))
    )

noncomputable def graph_matrix_strategy1 : Prop :=
  forall (model : ((@List (@List Int)) -> Prop)) (rows : (@List (@List Int))) (n : Int) (p : Int),
    TT &&
    emp **
    ((GraphMatrixFlat.store_graph n model p rows))
    |--
    (
    TT &&
    (“ (model rows) ”) &&
    emp **
    ((intArray2.full p n n rows))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure graph_matrix_Strategy_Correct : Type where
  graph_matrix_strategy2_correctness : graph_matrix_strategy2
  graph_matrix_strategy3_correctness : graph_matrix_strategy3
  graph_matrix_strategy4_correctness : graph_matrix_strategy4
  graph_matrix_strategy6_correctness : graph_matrix_strategy6
  graph_matrix_strategy7_correctness : graph_matrix_strategy7
  graph_matrix_strategy8_correctness : graph_matrix_strategy8
  graph_matrix_strategy9_correctness : graph_matrix_strategy9
  graph_matrix_strategy10_correctness : graph_matrix_strategy10
  graph_matrix_strategy11_correctness : graph_matrix_strategy11
  graph_matrix_strategy1_correctness : graph_matrix_strategy1

end SimpleC.EE.QCP_demos_LLM.generated.graph_matrix_strategy_goal
