import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open MonadLib MonadLib.StateRelMonad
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

noncomputable def prim_forward_star_heap_safety_wit_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_u" ) )) # Ptr |->_)
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_u" ) )) # Ptr |->_)
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_v" ) )) # Ptr |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_4 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_v" ) )) # Ptr |->_)
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_5 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_wt" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_6 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "out_wt" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_7 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "from_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_8 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "from_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_9 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "to_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_4 (2 * m))
  ** ((( &( "from_new" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_10 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "to_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_4 (2 * m))
  ** ((( &( "from_new" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_11 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "weight_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_5 (2 * m))
  ** ((( &( "to_new" ) )) # Ptr |-> (retval_5))
  ** (intArray.undef_full retval_4 (2 * m))
  ** ((( &( "from_new" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_12 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "weight_new" ) )) # Ptr |->_)
  ** (intArray.undef_full retval_5 (2 * m))
  ** ((( &( "to_new" ) )) # Ptr |-> (retval_5))
  ** (intArray.undef_full retval_4 (2 * m))
  ** ((( &( "from_new" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_13 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval_6 (2 * m))
  ** ((( &( "weight_new" ) )) # Ptr |-> (retval_6))
  ** (intArray.undef_full retval_5 (2 * m))
  ** ((( &( "to_new" ) )) # Ptr |-> (retval_5))
  ** (intArray.undef_full retval_4 (2 * m))
  ** ((( &( "from_new" ) )) # Ptr |-> (retval_4))
  ** (intArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_14 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_15 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_16 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_17 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_18 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_19 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_20 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_21 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_22 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_23 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_24 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_25 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_26 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_27 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_28 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_29 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def prim_forward_star_heap_safety_wit_30 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_31 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_32 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) (((2 * i) + 1) + 1) ((l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_33 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (retval : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "link" ) )) # Ptr |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "first" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_34 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (retval : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "link" ) )) # Ptr |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "first" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_35 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval_2 (2 * m))
  ** ((( &( "link" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval n)
  ** ((( &( "first" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_36 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg first i n)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.undef_full link (2 * m))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_37 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg first i n)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.undef_full link (2 * m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_38 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg first (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg first (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.undef_full link (2 * m))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_39 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg first i n)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.undef_full link (2 * m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_40 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (2 * m))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g)) (PreH14 : (PrimEnv g src)) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_41 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (2 * m))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g)) (PreH14 : (PrimEnv g src)) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_42 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_43 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_44 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg link (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg link (i + 1) (2 * m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_45 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_46 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (2 * m))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g)) (PreH14 : (PrimEnv g src)) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH16 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_47 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (2 * m))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g)) (PreH14 : (PrimEnv g src)) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH16 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_48 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full link (2 * m) ((@replace_Znth Int) (i) ((Znth u l_first (0 : Int))) (l_link)))
  ** (intArray.full first n ((@replace_Znth Int) (u) (i) (l_first)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** ((( &( "link" ) )) # Ptr |-> (link))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_49 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval_3 n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 n)
  ** ((( &( "lowcost" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval n)
  ** ((( &( "visited" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_50 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_51 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_forward_star_heap_safety_wit_52 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_53 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_54 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg edge_parent (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg edge_parent (i + 1) n)
  ** (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_55 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "heap_capacity" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (((2 * m) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * m) + 2)) ”

noncomputable def prim_forward_star_heap_safety_wit_56 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "heap_capacity" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_57 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "heap_capacity" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_58 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "heap_capacity" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_59 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "heap_size" ) )) # Int |->_)
  ** (intArray.undef_full retval_3 n)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 ((2 * m) + 2))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval ((2 * m) + 2))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (retval))
  ** ((( &( "heap_capacity" ) )) # Int |-> (((2 * m) + 2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_60 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "pos_i" ) )) # Int |->_)
  ** ((( &( "heap_size" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval_3 n)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (retval_3))
  ** (intArray.undef_full retval_2 ((2 * m) + 2))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (retval_2))
  ** (intArray.undef_full retval ((2 * m) + 2))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (retval))
  ** ((( &( "heap_capacity" ) )) # Int |-> (((2 * m) + 2)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_61 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "pos_i" ) )) # Int |-> (pos_i))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_62 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "pos_i" ) )) # Int |-> (pos_i))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_63 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg heap_pos (0 : Int) (pos_i + 1) (((@repeat_Z Int) ((-1)) (pos_i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg heap_pos (pos_i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "pos_i" ) )) # Int |-> (pos_i))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
|--
  “ ((pos_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos_i + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_64 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_65 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_66 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_67 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_68 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "chosen" ) )) # Int |->_)
  ** ((( &( "heap_size" ) )) # Int |-> ((heap_size + 1)))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_add (queue_map_empty) ((0 : Int)) ((0 : Int))) (heap_size + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_69 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH21 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_70 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (minIndex : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= chosen)) (PreH10 : (chosen < n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : ((0 : Int) <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X)) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min)) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.missing_i first minIndex (0 : Int) n l_first)
  ** (((first + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_first) ((0 : Int)))))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (((visited + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_visited) ((0 : Int)))))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_71 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (minIndex : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= chosen)) (PreH10 : (chosen < n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : ((0 : Int) <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X)) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min)) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.missing_i first minIndex (0 : Int) n l_first)
  ** (((first + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_first) ((0 : Int)))))
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (((visited + (minIndex * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
|--
  “ ((chosen + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (chosen + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_72 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (1 <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : ((0 : Int) <= selected)) (PreH14 : (selected < n)) (PreH15 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g)) (PreH20 : (PrimEnv g src)) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_73 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (1 <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : ((0 : Int) <= selected)) (PreH14 : (selected < n)) (PreH15 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g)) (PreH20 : (PrimEnv g src)) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_74 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge ≠ (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : ((0 : Int) <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_75 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_76 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_77 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge < (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_78 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH2 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH3 : (current_edge < (2 * m))) (PreH4 : ((0 : Int) <= current_edge)) (PreH5 : (current_edge ≠ (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : ((0 : Int) <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_79 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_80 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_81 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge >= (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_82 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge >= (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_cur)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_83 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : ((0 : Int) <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "out_i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_84 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (chosen >= n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "out_i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_85 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : ((0 : Int) <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "mst_idx" ) )) # Int |->_)
  ** ((( &( "out_i" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_86 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (chosen >= n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "mst_idx" ) )) # Int |->_)
  ** ((( &( "out_i" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_87 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1))) (PreH13 : (mst_idx = (out_i - 1))) (PreH14 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent)) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (prim_state_graph_matches rg s)) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH29 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH30 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_forward_star_heap_safety_wit_88 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1))) (PreH13 : (mst_idx = (out_i - 1))) (PreH14 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent)) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (prim_state_graph_matches rg s)) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH29 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH30 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_89 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth out_i l_edge_parent (0 : Int)) = (-1))) (PreH2 : (out_i < n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1))) (PreH14 : (mst_idx = (out_i - 1))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent)) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH28 : (prim_state_graph_matches rg s)) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH30 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ False ”

noncomputable def prim_forward_star_heap_safety_wit_90 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH2 : (out_i < n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1))) (PreH14 : (mst_idx = (out_i - 1))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent)) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH28 : (prim_state_graph_matches rg s)) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH30 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_forward_star_heap_safety_wit_91 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > (Znth out_i l_edge_parent (0 : Int)))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1))) (PreH15 : (mst_idx = (out_i - 1))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g)) (PreH20 : (PrimEnv g src)) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH24 : (growing_subgraph_state g s)) (PreH25 : (visited_matches_state g s l_visited)) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent)) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH29 : (prim_state_graph_matches rg s)) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH31 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ False ”

noncomputable def prim_forward_star_heap_safety_wit_92 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1))) (PreH15 : (mst_idx = (out_i - 1))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g)) (PreH20 : (PrimEnv g src)) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH24 : (growing_subgraph_state g s)) (PreH25 : (visited_matches_state g s l_visited)) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent)) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH29 : (prim_state_graph_matches rg s)) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH31 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((2 * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * m)) ”

noncomputable def prim_forward_star_heap_safety_wit_93 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1))) (PreH15 : (mst_idx = (out_i - 1))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g)) (PreH20 : (PrimEnv g src)) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH24 : (growing_subgraph_state g s)) (PreH25 : (visited_matches_state g s l_visited)) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent)) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH29 : (prim_state_graph_matches rg s)) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH31 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def prim_forward_star_heap_safety_wit_94 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth out_i l_edge_parent (0 : Int)) >= (2 * m))) (PreH2 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH3 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ False ”

noncomputable def prim_forward_star_heap_safety_wit_95 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth out_i l_edge_parent (0 : Int)) < (2 * m))) (PreH2 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH3 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_96 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth out_i l_edge_parent (0 : Int)) < (2 * m))) (PreH2 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH3 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_forward_star_heap_safety_wit_97 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (mst_idx >= (n - 1))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) < (2 * m))) (PreH3 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH4 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1))) (PreH17 : (mst_idx = (out_i - 1))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH20 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH26 : (growing_subgraph_state g s)) (PreH27 : (visited_matches_state g s l_visited)) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent)) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH31 : (prim_state_graph_matches rg s)) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH33 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH35 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "edge_id" ) )) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ False ”

noncomputable def prim_forward_star_heap_safety_wit_98 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg out_wt (0 : Int) (mst_idx + 1) (l_out_wt ++ ((Znth edge_id l_weight_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_wt (mst_idx + 1) (n - 1))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** ((( &( "edge_id" ) )) # Int |-> (edge_id))
  ** ((( &( "mst_idx" ) )) # Int |-> (mst_idx))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((mst_idx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mst_idx + 1)) ”

noncomputable def prim_forward_star_heap_safety_wit_99 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg out_wt (0 : Int) (mst_idx + 1) (l_out_wt ++ ((Znth edge_id l_weight_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_wt (mst_idx + 1) (n - 1))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** ((( &( "mst_idx" ) )) # Int |-> ((mst_idx + 1)))
  ** ((( &( "out_i" ) )) # Int |-> (out_i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (n))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((out_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out_i + 1)) ”

noncomputable def prim_forward_star_heap_entail_wit_1 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_6 (2 * m))
  ** (intArray.undef_full retval_5 (2 * m))
  ** (intArray.undef_full retval_4 (2 * m))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  EX l_from_new_prefix : (List Int), EX l_to_new_prefix : (List Int), EX l_weight_new_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (0 : Int) g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.seg retval_4 (0 : Int) (2 * (0 : Int)) l_from_new_prefix)
  ** (intArray.undef_seg retval_4 (2 * (0 : Int)) (2 * m))
  ** (intArray.seg retval_5 (0 : Int) (2 * (0 : Int)) l_to_new_prefix)
  ** (intArray.undef_seg retval_5 (2 * (0 : Int)) (2 * m))
  ** (intArray.seg retval_6 (0 : Int) (2 * (0 : Int)) l_weight_new_prefix)
  ** (intArray.undef_seg retval_6 (2 * (0 : Int)) (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_3 (2 * m))
  ** (intArray.undef_full retval_2 (2 * m))
  ** (intArray.undef_full retval (2 * m))
|--
  EX l_from_new_prefix : (List Int), EX l_to_new_prefix : (List Int), EX l_weight_new_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (0 : Int) g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.seg retval (0 : Int) (2 * (0 : Int)) l_from_new_prefix)
  ** (intArray.undef_seg retval (2 * (0 : Int)) (2 * m))
  ** (intArray.seg retval_2 (0 : Int) (2 * (0 : Int)) l_to_new_prefix)
  ** (intArray.undef_seg retval_2 (2 * (0 : Int)) (2 * m))
  ** (intArray.seg retval_3 (0 : Int) (2 * (0 : Int)) l_weight_new_prefix)
  ** (intArray.undef_seg retval_3 (2 * (0 : Int)) (2 * m))
)

noncomputable def prim_forward_star_heap_entail_wit_2 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) (((2 * i) + 1) + 1) ((l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  EX l_from_new_prefix_2 : (List Int), EX l_to_new_prefix_2 : (List Int), EX l_weight_new_prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (i + 1) g l_from_new_prefix_2 l_to_new_prefix_2 l_weight_new_prefix_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * (i + 1)) l_from_new_prefix_2)
  ** (intArray.undef_seg from_new (2 * (i + 1)) (2 * m))
  ** (intArray.seg to_new (0 : Int) (2 * (i + 1)) l_to_new_prefix_2)
  ** (intArray.undef_seg to_new (2 * (i + 1)) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * (i + 1)) l_weight_new_prefix_2)
  ** (intArray.undef_seg weight_new (2 * (i + 1)) (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) (((2 * i) + 1) + 1) ((l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
|--
  EX l_from_new_prefix_2 : (List Int), EX l_to_new_prefix_2 : (List Int), EX l_weight_new_prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (i + 1) g l_from_new_prefix_2 l_to_new_prefix_2 l_weight_new_prefix_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.seg from_new (0 : Int) (2 * (i + 1)) l_from_new_prefix_2)
  ** (intArray.seg to_new (0 : Int) (2 * (i + 1)) l_to_new_prefix_2)
  ** (intArray.seg weight_new (0 : Int) (2 * (i + 1)) l_weight_new_prefix_2)
)

noncomputable def prim_forward_star_heap_entail_wit_3 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_2 (2 * m))
  ** (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  EX l_from_new : (List Int), EX l_to_new : (List Int), EX l_weight_new : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg retval (0 : Int) n)
  ** (intArray.undef_full retval_2 (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  EX l_from_new : (List Int), EX l_to_new : (List Int), EX l_weight_new : (List Int),
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
)

noncomputable def prim_forward_star_heap_entail_wit_4 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg first (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg first (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.undef_full link (2 * m))
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new_2)) l_from_new_2)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new_2)) l_to_new_2)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new_2)) l_weight_new_2)
  ** (intArray.seg first (0 : Int) (i + 1) ((@repeat_Z Int) ((-1)) ((i + 1))))
  ** (intArray.undef_seg first (i + 1) n)
  ** (intArray.undef_full link (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_4_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_5 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg first i n)
  ** (intArray.undef_full link (2 * m))
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.seg link (0 : Int) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg link (0 : Int) (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
)

noncomputable def prim_forward_star_heap_entail_wit_6 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg link (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg link (i + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.seg link (0 : Int) (i + 1) ((@repeat_Z Int) ((-1)) ((i + 1))))
  ** (intArray.undef_seg link (i + 1) (2 * m))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_6_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_7 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  EX l_first : (List Int), EX l_link : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g (0 : Int) l_from_new_2 l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (first_link_matches_inserted_vertex_directed_edges g (0 : Int) l_from_new ((@repeat_Z Int) ((-1)) (n)) ((@repeat_Z Int) ((-1)) (i))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_7_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (first_link_matches_inserted_vertex_directed_edges g (0 : Int) l_from_new ((@repeat_Z Int) ((-1)) (n)) ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_entail_wit_8 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ ((Znth i l_from_new (0 : Int)) = ((@Znth Int) (i) (l_from_new_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth i l_from_new (0 : Int))) ” &&
  “ ((Znth i l_from_new (0 : Int)) < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new_2)) l_from_new_2)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new_2)) l_to_new_2)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new_2)) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ ((Znth i l_from_new (0 : Int)) = ((@Znth Int) (i) (l_from_new_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth i l_from_new (0 : Int))) ” &&
  “ ((Znth i l_from_new (0 : Int)) < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new_2 l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_new ((@Zlength Int) (l_from_new_2)) l_from_new_2)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new_2)) l_to_new_2)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new_2)) l_weight_new_2)
)

noncomputable def prim_forward_star_heap_entail_wit_9 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full link (2 * m) ((@replace_Znth Int) (i) ((Znth u l_first (0 : Int))) (l_link)))
  ** (intArray.full first n ((@replace_Znth Int) (u) (i) (l_first)))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1) l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1) l_from_new_2 ((@replace_Znth Int) (u) (i) (l_first)) ((@replace_Znth Int) (i) ((Znth u l_first (0 : Int))) (l_link))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
)

noncomputable def prim_forward_star_heap_entail_wit_10 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_3 n)
  ** (intArray.undef_full retval_2 n)
  ** (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.seg retval_2 (0 : Int) (0 : Int) ((@repeat_Z Int) (1000000000) ((0 : Int))))
  ** (intArray.undef_seg retval_2 (0 : Int) n)
  ** (intArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (intArray.undef_seg retval (0 : Int) n)
  ** (intArray.seg retval_3 (0 : Int) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg retval_3 (0 : Int) n)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_10_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)

noncomputable def prim_forward_star_heap_entail_wit_10_split_goal_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_forward_star_heap_entail_wit_10_split_goal_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_forward_star_heap_entail_wit_10_split_goal_4 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_forward_star_heap_entail_wit_11 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg edge_parent (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg edge_parent (i + 1) n)
  ** (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.seg lowcost (0 : Int) (i + 1) ((@repeat_Z Int) (1000000000) ((i + 1))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.seg edge_parent (0 : Int) (i + 1) ((@repeat_Z Int) ((-1)) ((i + 1))))
  ** (intArray.undef_seg edge_parent (i + 1) n)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_11_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_11_split_goal_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_11_split_goal_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_12 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_3 n)
  ** (intArray.undef_full retval_2 ((2 * m) + 2))
  ** (intArray.undef_full retval ((2 * m) + 2))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (((2 * m) + 2) = ((2 * m) + 2)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg retval (0 : Int) ((2 * m) + 2))
  ** (intArray.undef_seg retval_2 (0 : Int) ((2 * m) + 2))
  ** (intArray.seg retval_3 (0 : Int) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg retval_3 (0 : Int) n)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_12_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n)))

noncomputable def prim_forward_star_heap_entail_wit_12_split_goal_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def prim_forward_star_heap_entail_wit_12_split_goal_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n)))

noncomputable def prim_forward_star_heap_entail_wit_12_split_goal_4 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_forward_star_heap_entail_wit_13 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg heap_pos (0 : Int) (pos_i + 1) (((@repeat_Z Int) ((-1)) (pos_i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg heap_pos (pos_i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ ((0 : Int) <= (pos_i + 1)) ” &&
  “ ((pos_i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) (pos_i + 1) ((@repeat_Z Int) ((-1)) ((pos_i + 1))))
  ** (intArray.undef_seg heap_pos (pos_i + 1) n)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (pos_i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((pos_i + 1)))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_13_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((-1)) (pos_i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((pos_i + 1))))

noncomputable def prim_forward_star_heap_entail_wit_14 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX queue_map_empty : partial_map, EX queue_map_initial : partial_map,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ (queue_map_empty = partial_map_empty) ” &&
  “ (partial_map_absent queue_map_empty src) ” &&
  “ (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
|--
  EX queue_map_initial : partial_map,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ (partial_map_absent partial_map_empty src) ” &&
  “ (prim_queue_map_initial partial_map_empty queue_map_initial src (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 partial_map_empty heap_size)
)

noncomputable def prim_forward_star_heap_entail_wit_15 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_add (queue_map_empty) ((0 : Int)) ((0 : Int))) (heap_size + 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost : (List Int), EX l_visited : (List Int), EX l_edge_parent : (List Int), EX queue_map : partial_map, EX s : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (heap_size + 1)) ” &&
  “ ((heap_size + 1) <= heap_capacity_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_loop_state g src (0 : Int) s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (((0 : Int) < n) -> ((heap_size + 1) > (0 : Int))) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map (heap_size + 1))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  EX queue_map : partial_map, EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= ((2 * m) + 2)) ” &&
  “ (prim_heap_loop_state g (0 : Int) (0 : Int) s ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) ((@repeat_Z Int) ((-1)) (n)) (partial_map_add (partial_map_empty) ((0 : Int)) ((0 : Int))) X) ” &&
  “ (((0 : Int) < n) -> (((0 : Int) + 1) > (0 : Int))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_16 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) (popped : (Int × Int)) (key_out_v : Int) (data_out_v : Int) ,
forall (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped)) (PreH4 : (chosen < n)) (PreH5 : (heap_size > (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : ((0 : Int) <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH25 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH26 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_remove (queue_map) ((item_data (popped)))) (heap_size - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before : partial_map, EX queue_map_2 : partial_map, EX s_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen < n) ” &&
  “ ((0 : Int) <= (heap_size - 1)) ” &&
  “ ((heap_size - 1) < heap_capacity_2) ” &&
  “ ((0 : Int) <= data_out_v) ” &&
  “ (data_out_v < n) ” &&
  “ (INT_MIN <= key_out_v) ” &&
  “ (key_out_v <= INT_MAX) ” &&
  “ (prim_heap_loop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_before X) ” &&
  “ (prim_queue_map_pop queue_map_before queue_map_2 data_out_v key_out_v) ” &&
  “ (prim_heap_after_pop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_before queue_map_2 data_out_v key_out_v X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.missing_i first data_out_v (0 : Int) n l_first_2)
  ** (((first + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_first_2) ((0 : Int)))))
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.missing_i visited data_out_v (0 : Int) n l_visited_2)
  ** (((visited + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_visited_2) ((0 : Int)))))
  ** (intArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 (heap_size - 1))
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (first : Int) (visited : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) (popped : (Int × Int)) (key_out_v : Int) (data_out_v : Int) ,
forall (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped)) (PreH4 : (chosen < n)) (PreH5 : (heap_size > (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : ((0 : Int) <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH25 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH26 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_remove (queue_map) ((item_data (popped)))) (heap_size - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full visited n l_visited)
|--
  EX l_first_2 : (List Int), EX l_visited_2 : (List Int), EX queue_map_before : partial_map, EX queue_map_2 : partial_map, EX s_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen < n) ” &&
  “ ((0 : Int) <= (heap_size - 1)) ” &&
  “ ((heap_size - 1) < heap_capacity_2) ” &&
  “ ((0 : Int) <= data_out_v) ” &&
  “ (data_out_v < n) ” &&
  “ (INT_MIN <= key_out_v) ” &&
  “ (key_out_v <= INT_MAX) ” &&
  “ (prim_heap_loop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before X) ” &&
  “ (prim_queue_map_pop queue_map_before queue_map_2 data_out_v key_out_v) ” &&
  “ (prim_heap_after_pop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before queue_map_2 data_out_v key_out_v X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first_2 l_link) ”
  &&  (intArray.missing_i first data_out_v (0 : Int) n l_first_2)
  ** (((first + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_first_2) ((0 : Int)))))
  ** (intArray.missing_i visited data_out_v (0 : Int) n l_visited_2)
  ** (((visited + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_visited_2) ((0 : Int)))))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 (heap_size - 1))
)

noncomputable def prim_forward_star_heap_entail_wit_17 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (minIndex : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= chosen)) (PreH10 : (chosen < n)) (PreH11 : ((0 : Int) <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : ((0 : Int) <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X)) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min)) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.missing_i first minIndex (0 : Int) n l_first)
  ** (((first + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_first) ((0 : Int)))))
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (((visited + (minIndex * sizeof(INT)))) # Int |-> (1))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
|--
  EX selected : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur : (List Int), EX l_edge_parent_cur : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur : partial_map, EX s_2 : St, EX s_after : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src (chosen + 1) s_2 s_after l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur ((@Znth Int) (minIndex) (l_first) ((0 : Int))) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (minIndex : Int) (min : Int) (first : Int) (visited : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (((@Znth Int) (minIndex) (l_first) ((0 : Int))) <= INT_MAX)) (PreH3 : (1 >= INT_MIN)) (PreH4 : (((@Znth Int) (minIndex) (l_first) ((0 : Int))) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : ((0 : Int) <= chosen)) (PreH14 : (chosen < n)) (PreH15 : ((0 : Int) <= heap_size)) (PreH16 : (heap_size < heap_capacity_2)) (PreH17 : ((0 : Int) <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (INT_MIN <= min)) (PreH20 : (min <= INT_MAX)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X)) (PreH22 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min)) (PreH23 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g)) (PreH28 : (PrimEnv g src)) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.missing_i first minIndex (0 : Int) n l_first)
  ** (((first + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_first) ((0 : Int)))))
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (((visited + (minIndex * sizeof(INT)))) # Int |-> (1))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
|--
  EX selected : Int, EX l_first_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur : partial_map, EX s_2 : St, EX s_after : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src (chosen + 1) s_2 s_after l_from_new l_first_2 l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited_2)) l_edge_parent_2 l_lowcost l_edge_parent ((@Znth Int) (minIndex) (l_first) ((0 : Int))) selected min queue_map_before_2 l_lowcost l_edge_parent queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first_2 l_link) ”
  &&  (intArray.full first n l_first_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited_2)))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
)

noncomputable def prim_forward_star_heap_entail_wit_18 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) (n_after : Int) ,
forall (PreH1 : (partial_map_update_or_add_size queue_map_cur heap_size n_after (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int)))) (PreH2 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH3 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH4 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH5 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH6 : (current_edge < (2 * m))) (PreH7 : ((0 : Int) <= current_edge)) (PreH8 : (current_edge ≠ (-1))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m) + 2) < INT_MAX)) (PreH13 : (((4 * m) + 6) < INT_MAX)) (PreH14 : (((2 * m) + 2) <= 100000)) (PreH15 : (src = (0 : Int))) (PreH16 : (heap_capacity_2 = ((2 * m) + 2))) (PreH17 : (1 <= chosen)) (PreH18 : (chosen <= n)) (PreH19 : ((0 : Int) <= heap_size)) (PreH20 : (heap_size <= heap_capacity_2)) (PreH21 : ((0 : Int) <= selected)) (PreH22 : (selected < n)) (PreH23 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g)) (PreH28 : (PrimEnv g src)) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_update_or_add (queue_map_cur) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int)))) n_after)
  ** (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  EX current_edge_2 : Int, EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_lowcost_next : (List Int), EX l_edge_parent_next : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX queue_map_next : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= heap_capacity_2) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ (INT_MIN <= (Znth current_edge l_weight_new (0 : Int))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) < ((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (l_lowcost_cur_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (((@replace_Znth Int) (selected_2) (1) (l_visited_2))) ((0 : Int))) = (0 : Int)) ” &&
  “ (current_edge_2 = ((@Znth Int) (current_edge) (l_link_2) ((0 : Int)))) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) = ((@Znth Int) (current_edge) (l_to_new_2) ((0 : Int)))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) = ((@Znth Int) (current_edge) (l_weight_new_2) ((0 : Int)))) ” &&
  “ (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))))) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_next l_edge_parent_next current_edge_2 selected_2 min queue_map_before_2 l_lowcost_next l_edge_parent_next queue_map_next X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_next)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_next)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next n_after)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (n_after : Int) ,
forall (PreH1 : (partial_map_update_or_add_size queue_map_cur heap_size n_after (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int)))) (PreH2 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH3 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH4 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH5 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH6 : (current_edge < (2 * m))) (PreH7 : ((0 : Int) <= current_edge)) (PreH8 : (current_edge ≠ (-1))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m) + 2) < INT_MAX)) (PreH13 : (((4 * m) + 6) < INT_MAX)) (PreH14 : (((2 * m) + 2) <= 100000)) (PreH15 : (src = (0 : Int))) (PreH16 : (heap_capacity_2 = ((2 * m) + 2))) (PreH17 : (1 <= chosen)) (PreH18 : (chosen <= n)) (PreH19 : ((0 : Int) <= heap_size)) (PreH20 : (heap_size <= heap_capacity_2)) (PreH21 : ((0 : Int) <= selected)) (PreH22 : (selected < n)) (PreH23 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g)) (PreH28 : (PrimEnv g src)) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= ((2 * m) + 2)) ” &&
  “ (INT_MIN <= (Znth current_edge l_weight_new (0 : Int))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) < ((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (l_lowcost_cur_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (((@replace_Znth Int) (selected) (1) (l_visited))) ((0 : Int))) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) = ((@Znth Int) (current_edge) (l_to_new) ((0 : Int)))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) = ((@Znth Int) (current_edge) (l_weight_new) ((0 : Int)))) ” &&
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)) ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)) ((@Znth Int) (current_edge) (l_link) ((0 : Int))) selected min queue_map_before_2 ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)) ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)) (partial_map_update_or_add (queue_map_cur) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int)))) X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_1 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_lowcost_next : (List Int)) (l_edge_parent_next : (List Int)) (queue_map_before : partial_map) (queue_map_cur_2 : partial_map) (queue_map_next : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (heap_size : Int) (chosen : Int) (cur_edge : Int) (to_node : Int) (edge_weight : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= selected)) (PreH14 : (selected < n)) (PreH15 : ((0 : Int) <= cur_edge)) (PreH16 : (cur_edge < (2 * m))) (PreH17 : ((0 : Int) <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Int) (to_node) (l_lowcost_cur) ((0 : Int))))) (PreH22 : (((@Znth Int) (to_node) (((@replace_Znth Int) (selected) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH23 : (current_edge = ((@Znth Int) (cur_edge) (l_link) ((0 : Int))))) (PreH24 : (to_node = ((@Znth Int) (cur_edge) (l_to_new) ((0 : Int))))) (PreH25 : (edge_weight = ((@Znth Int) (cur_edge) (l_weight_new) ((0 : Int))))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g)) (PreH32 : (PrimEnv g src)) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full link (2 * m) l_link)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_next)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_next)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_3 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur (Znth cur_edge l_link (0 : Int)) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur queue_map_cur_3 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_3 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_lowcost_next : (List Int)) (l_edge_parent_next : (List Int)) (queue_map_before : partial_map) (queue_map_cur_2 : partial_map) (queue_map_next : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (heap_size : Int) (chosen : Int) (cur_edge : Int) (to_node : Int) (edge_weight : Int) (min : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= selected)) (PreH14 : (selected < n)) (PreH15 : ((0 : Int) <= cur_edge)) (PreH16 : (cur_edge < (2 * m))) (PreH17 : ((0 : Int) <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Int) (to_node) (l_lowcost_cur) ((0 : Int))))) (PreH22 : (((@Znth Int) (to_node) (((@replace_Znth Int) (selected) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH23 : (current_edge = ((@Znth Int) (cur_edge) (l_link) ((0 : Int))))) (PreH24 : (to_node = ((@Znth Int) (cur_edge) (l_to_new) ((0 : Int))))) (PreH25 : (edge_weight = ((@Znth Int) (cur_edge) (l_weight_new) ((0 : Int))))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g)) (PreH32 : (PrimEnv g src)) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_3 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_next l_edge_parent_next (Znth cur_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_next l_edge_parent_next (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)) X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_2 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH3 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH4 : (current_edge < (2 * m))) (PreH5 : ((0 : Int) <= current_edge)) (PreH6 : (current_edge ≠ (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m) + 2) < INT_MAX)) (PreH11 : (((4 * m) + 6) < INT_MAX)) (PreH12 : (((2 * m) + 2) <= 100000)) (PreH13 : (src = (0 : Int))) (PreH14 : (heap_capacity_2 = ((2 * m) + 2))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : ((0 : Int) <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : ((0 : Int) <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g)) (PreH26 : (PrimEnv g src)) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full link (2 * m) l_link)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link (0 : Int)) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH3 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH4 : (current_edge < (2 * m))) (PreH5 : ((0 : Int) <= current_edge)) (PreH6 : (current_edge ≠ (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m) + 2) < INT_MAX)) (PreH11 : (((4 * m) + 6) < INT_MAX)) (PreH12 : (((2 * m) + 2) <= 100000)) (PreH13 : (src = (0 : Int))) (PreH14 : (heap_capacity_2 = ((2 * m) + 2))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : ((0 : Int) <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : ((0 : Int) <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g)) (PreH26 : (PrimEnv g src)) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_3 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > (Znth current_edge l_to_new (0 : Int)))) (PreH2 : (current_edge < (2 * m))) (PreH3 : ((0 : Int) <= current_edge)) (PreH4 : (current_edge ≠ (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : ((0 : Int) <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : ((0 : Int) <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full link (2 * m) l_link)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link (0 : Int)) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) > (Znth current_edge l_to_new (0 : Int)))) (PreH2 : (current_edge < (2 * m))) (PreH3 : ((0 : Int) <= current_edge)) (PreH4 : (current_edge ≠ (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : ((0 : Int) <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : ((0 : Int) <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_4 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_to_new (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH3 : (current_edge < (2 * m))) (PreH4 : ((0 : Int) <= current_edge)) (PreH5 : (current_edge ≠ (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : ((0 : Int) <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full link (2 * m) l_link)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link (0 : Int)) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : ((Znth current_edge l_to_new (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH3 : (current_edge < (2 * m))) (PreH4 : ((0 : Int) <= current_edge)) (PreH5 : (current_edge ≠ (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : ((0 : Int) <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_5 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) >= (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link (0 : Int)) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) >= (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_6 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (-1) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) > current_edge)) (PreH2 : (current_edge ≠ (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : ((0 : Int) <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_19_7 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge >= (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_edge_parent_cur_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (-1) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_cur_2)
  ** (intArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (intArray.full edge_parent n l_edge_parent_cur_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : (current_edge >= (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_20 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge = (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : ((0 : Int) <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_2 : partial_map, EX s_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_loop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ ((chosen < n) -> (heap_size > (0 : Int))) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) ,
forall (PreH1 : (current_edge = (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : ((0 : Int) <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St,
  “ ((0 : Int) <= chosen) ” &&
  “ (prim_heap_loop_state g (0 : Int) chosen s_2 l_lowcost_cur ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_cur queue_map_cur X) ” &&
  “ ((chosen < n) -> (heap_size > (0 : Int))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_21_1 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : ((0 : Int) <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "chosen" ) )) # Int |-> (chosen))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_wt : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  ((( &( "chosen" ) )) # Int |-> (n))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) (0 : Int) l_out_u)
  ** (intArray.undef_seg out_u (0 : Int) (n - 1))
  ** (intArray.seg out_v (0 : Int) (0 : Int) l_out_v)
  ** (intArray.undef_seg out_v (0 : Int) (n - 1))
  ** (intArray.seg out_wt (0 : Int) (0 : Int) l_out_wt)
  ** (intArray.undef_seg out_wt (0 : Int) (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) ,
forall (PreH1 : (heap_size <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : ((0 : Int) <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : ((0 : Int) <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (chosen = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ (prim_heap_done_state g (0 : Int) s_2 l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g (0 : Int) s_2 l_edge_parent) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_21_2 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (chosen >= n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "chosen" ) )) # Int |-> (chosen))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_wt : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  ((( &( "chosen" ) )) # Int |-> (n))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) (0 : Int) l_out_u)
  ** (intArray.undef_seg out_u (0 : Int) (n - 1))
  ** (intArray.seg out_v (0 : Int) (0 : Int) l_out_v)
  ** (intArray.undef_seg out_v (0 : Int) (n - 1))
  ** (intArray.seg out_wt (0 : Int) (0 : Int) l_out_wt)
  ** (intArray.undef_seg out_wt (0 : Int) (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (queue_map : partial_map) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) ,
forall (PreH1 : (chosen >= n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (chosen = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ (prim_heap_done_state g (0 : Int) s_2 l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g (0 : Int) s_2 l_edge_parent) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_22 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (mst_idx < (n - 1))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) < (2 * m))) (PreH3 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH4 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1))) (PreH17 : (mst_idx = (out_i - 1))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH20 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH26 : (growing_subgraph_state g s)) (PreH27 : (visited_matches_state g s l_visited)) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent)) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH31 : (prim_state_graph_matches rg s)) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH33 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH35 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_wt_2 : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int))) ” &&
  “ ((Znth out_i l_edge_parent (0 : Int)) < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ ((Znth out_i l_edge_parent (0 : Int)) = ((@Znth Int) (out_i) (l_edge_parent_2) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg_2 s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u_2 l_out_v_2 l_out_wt_2 g rg_2 l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u_2)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v_2)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt_2)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.missing_i from_new (Znth out_i l_edge_parent (0 : Int)) (0 : Int) (2 * m) l_from_new_2)
  ** (((from_new + ((Znth out_i l_edge_parent (0 : Int)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_from_new_2) ((0 : Int)))))
  ** (intArray.missing_i to_new (Znth out_i l_edge_parent (0 : Int)) (0 : Int) (2 * m) l_to_new_2)
  ** (((to_new + ((Znth out_i l_edge_parent (0 : Int)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_to_new_2) ((0 : Int)))))
  ** (intArray.missing_i weight_new (Znth out_i l_edge_parent (0 : Int)) (0 : Int) (2 * m) l_weight_new_2)
  ** (((weight_new + ((Znth out_i l_edge_parent (0 : Int)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_weight_new_2) ((0 : Int)))))
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.missing_i edge_parent out_i (0 : Int) n l_edge_parent_2)
  ** (((edge_parent + (out_i * sizeof(INT)))) # Int |-> (((@Znth Int) (out_i) (l_edge_parent_2) ((0 : Int)))))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) ,
forall (PreH1 : (mst_idx < (n - 1))) (PreH2 : ((Znth out_i l_edge_parent (0 : Int)) < (2 * m))) (PreH3 : ((0 : Int) <= (Znth out_i l_edge_parent (0 : Int)))) (PreH4 : ((Znth out_i l_edge_parent (0 : Int)) ≠ (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1))) (PreH17 : (mst_idx = (out_i - 1))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH20 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g)) (PreH22 : (PrimEnv g src)) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH26 : (growing_subgraph_state g s)) (PreH27 : (visited_matches_state g s l_visited)) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent)) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH31 : (prim_state_graph_matches rg s)) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH33 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH34 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH35 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_weight_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_weight_new (0 : Int))) ” &&
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_to_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_to_new (0 : Int))) ” &&
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_from_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_from_new (0 : Int))) ” &&
  “ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) = (Znth out_i l_edge_parent (0 : Int))) ” &&
  “ ((Znth out_i l_edge_parent (0 : Int)) = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (prim_heap_done_state g (0 : Int) s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (prim_state_graph_matches rg_2 s) ” &&
  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) (out_i - 1) l_out_u l_out_v l_out_wt g rg_2 l_edge_parent l_from_new l_to_new l_weight_new) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_entail_wit_23 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg out_wt (0 : Int) (mst_idx + 1) (l_out_wt ++ ((Znth edge_id l_weight_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_wt (mst_idx + 1) (n - 1))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_wt_2 : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= (out_i + 1)) ” &&
  “ ((out_i + 1) <= n) ” &&
  “ ((mst_idx + 1) <= (n - 1)) ” &&
  “ ((mst_idx + 1) = ((out_i + 1) - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg_2 s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (mst_idx + 1) l_out_u_2 l_out_v_2 l_out_wt_2 g rg_2 l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ (((out_i + 1) < n) -> (((0 : Int) <= ((@Znth Int) ((out_i + 1)) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) ((out_i + 1)) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) l_out_u_2)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) l_out_v_2)
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.seg out_wt (0 : Int) (mst_idx + 1) l_out_wt_2)
  ** (intArray.undef_seg out_wt (mst_idx + 1) (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new_2)
  ** (intArray.full to_new (2 * m) l_to_new_2)
  ** (intArray.full weight_new (2 * m) l_weight_new_2)
  ** (intArray.full first n l_first_2)
  ** (intArray.full link (2 * m) l_link_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ (1 <= (out_i + 1)) ” &&
  “ ((out_i + 1) <= (state_vertex_count (s))) ” &&
  “ (((out_i - 1) + 1) <= ((state_vertex_count (s)) - 1)) ” &&
  “ (((out_i - 1) + 1) = ((out_i + 1) - 1)) ” &&
  “ (prim_heap_done_state g (0 : Int) s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (prim_state_graph_matches rg_2 s) ” &&
  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) ((out_i - 1) + 1) (l_out_u ++ (((@Znth Int) (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) (l_from_new) ((0 : Int))) :: (@List.nil Int))) (l_out_v ++ ((Znth ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) l_to_new (0 : Int)) :: (@List.nil Int))) (l_out_wt ++ ((Znth ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) l_weight_new (0 : Int)) :: (@List.nil Int))) g rg_2 l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ (((out_i + 1) < (state_vertex_count (s))) -> (((0 : Int) <= ((@Znth Int) ((out_i + 1)) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) ((out_i + 1)) (l_edge_parent) ((0 : Int))) < (2 * m)))) ”
  &&  emp
)

noncomputable def prim_forward_star_heap_return_wit_1 : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (out_i >= n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1))) (PreH14 : (mst_idx = (out_i - 1))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent)) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH28 : (prim_state_graph_matches rg s)) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH30 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((&((retval # "mst_tree")  ->ₛ "u")) # Ptr |-> (out_u))
  ** ((&((retval # "mst_tree")  ->ₛ "v")) # Ptr |-> (out_v))
  ** ((&((retval # "mst_tree")  ->ₛ "wt")) # Ptr |-> (out_wt))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX lru : (List Int), EX lrv : (List Int), EX lrwt : (List Int), EX rg_2 : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int), EX retval_u : Int, EX retval_v : Int, EX retval_wt : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_graph_matches_array n lru lrv lrwt g rg_2) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&((retval # "mst_tree")  ->ₛ "u")) # Ptr |-> (retval_u))
  ** (intArray.full retval_u (n - 1) lru)
  ** ((&((retval # "mst_tree")  ->ₛ "v")) # Ptr |-> (retval_v))
  ** (intArray.full retval_v (n - 1) lrv)
  ** ((&((retval # "mst_tree")  ->ₛ "wt")) # Ptr |-> (retval_wt))
  ** (intArray.full retval_wt (n - 1) lrwt)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.full r_from_new (2 * m) l_from_new_ret)
  ** (intArray.full r_to_new (2 * m) l_to_new_ret)
  ** (intArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (intArray.full r_first n l_first_ret)
  ** (intArray.full r_link (2 * m) l_link_ret)
  ** (intArray.full r_lowcost n l_lowcost_ret)
  ** (intArray.full r_visited n l_visited_ret)
  ** (intArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size)
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (out_i >= n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1))) (PreH14 : (mst_idx = (out_i - 1))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent)) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH28 : (prim_state_graph_matches rg s)) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH30 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH32 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX rg_2 : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_graph_matches_array n l_out_u l_out_v l_out_wt g rg_2) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full r_from_new (2 * m) l_from_new_ret)
  ** (intArray.full r_to_new (2 * m) l_to_new_ret)
  ** (intArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (intArray.full r_first n l_first_ret)
  ** (intArray.full r_link (2 * m) l_link_ret)
  ** (intArray.full r_lowcost n l_lowcost_ret)
  ** (intArray.full r_visited n l_visited_ret)
  ** (intArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size)
)

noncomputable def prim_forward_star_heap_partial_solve_wit_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((n - 1) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_4 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_5 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_4 (2 * m))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_4 (2 * m))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_6 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_5 (2 * m))
  ** (intArray.undef_full retval_4 (2 * m))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
|--
  “ ((2 * m) > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_5 (2 * m))
  ** (intArray.undef_full retval_4 (2 * m))
  ** (intArray.undef_full retval_3 (n - 1))
  ** (intArray.undef_full retval_2 (n - 1))
  ** (intArray.undef_full retval (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)

noncomputable def prim_forward_star_heap_partial_solve_wit_7 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((from_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lf (0 : Int))))
  ** (intArray.missing_i from_arr i (0 : Int) m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_8 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((from_new + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_9 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((to_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lt (0 : Int))))
  ** (intArray.missing_i to_arr i (0 : Int) m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_10 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((to_new + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_11 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((weight_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lw (0 : Int))))
  ** (intArray.missing_i weight_arr i (0 : Int) m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_12 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((weight_new + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)

noncomputable def prim_forward_star_heap_partial_solve_wit_13 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((to_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lt (0 : Int))))
  ** (intArray.missing_i to_arr i (0 : Int) m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_14 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((from_new + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.seg from_new (0 : Int) ((2 * i) + 1) (l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_15 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((from_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lf (0 : Int))))
  ** (intArray.missing_i from_arr i (0 : Int) m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_16 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new ((2 * i) + 1) (2 * m))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((to_new + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) ((2 * i) + 1) (l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_17 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((weight_arr + (i * sizeof(INT)))) # Int |-> ((Znth i lw (0 : Int))))
  ** (intArray.missing_i weight_arr i (0 : Int) m lw)
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_18 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg weight_new ((2 * i) + 1) (2 * m))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((weight_new + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg weight_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg from_new (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full to_arr m lt)
  ** (intArray.seg weight_new (0 : Int) ((2 * i) + 1) (l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))

noncomputable def prim_forward_star_heap_partial_solve_wit_19 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.undef_seg from_new (2 * i) (2 * m))
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.undef_seg to_new (2 * i) (2 * m))
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
  ** (intArray.undef_seg weight_new (2 * i) (2 * m))
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)

noncomputable def prim_forward_star_heap_partial_solve_wit_20 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new_prefix : (List Int)) (l_to_new_prefix : (List Int)) (l_weight_new_prefix : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (retval : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  “ ((2 * m) > (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (intArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (intArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)

noncomputable def prim_forward_star_heap_partial_solve_wit_21 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg first i n)
  ** (intArray.undef_full link (2 * m))
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((first + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg first (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.seg first (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_full link (2 * m))

noncomputable def prim_forward_star_heap_partial_solve_wit_22 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg link i (2 * m))
|--
  “ (i < (2 * m)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((link + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg link (i + 1) (2 * m))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.seg link (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_23 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i < (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (i < (2 * m)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((from_new + (i * sizeof(INT)))) # Int |-> ((Znth i l_from_new (0 : Int))))
  ** (intArray.missing_i from_new i (0 : Int) (2 * m) l_from_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_24 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ (u = ((@Znth Int) (i) (l_from_new) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((first + (u * sizeof(INT)))) # Int |-> ((Znth u l_first (0 : Int))))
  ** (intArray.missing_i first u (0 : Int) n l_first)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_25 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full first n l_first)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ (u = ((@Znth Int) (i) (l_from_new) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((first + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i first u (0 : Int) n l_first)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_26 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (u : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < (2 * m))) (PreH10 : (u = ((@Znth Int) (i) (l_from_new) ((0 : Int))))) (PreH11 : ((0 : Int) <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full first n ((@replace_Znth Int) (u) (i) (l_first)))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ (u = ((@Znth Int) (i) (l_from_new) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((link + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i link i (0 : Int) (2 * m) l_link)
  ** (intArray.full first n ((@replace_Znth Int) (u) (i) (l_first)))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (intArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (intArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)

noncomputable def prim_forward_star_heap_partial_solve_wit_27 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= (2 * m)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_28 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (retval : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= (2 * m)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_29 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i >= (2 * m))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (2 * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_2 n)
  ** (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= (2 * m)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_2 n)
  ** (intArray.undef_full retval n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_30 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((visited + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)

noncomputable def prim_forward_star_heap_partial_solve_wit_31 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)

noncomputable def prim_forward_star_heap_partial_solve_wit_32 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((edge_parent + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg edge_parent (i + 1) n)
  ** (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_33 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg edge_parent i n)
|--
  “ (((2 * m) + 2) > (0 : Int)) ” &&
  “ (i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_34 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval ((2 * m) + 2))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ (((2 * m) + 2) > (0 : Int)) ” &&
  “ (i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval ((2 * m) + 2))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_35 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g)) (PreH15 : (PrimEnv g src)) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval_2 ((2 * m) + 2))
  ** (intArray.undef_full retval ((2 * m) + 2))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.undef_full retval_2 ((2 * m) + 2))
  ** (intArray.undef_full retval ((2 * m) + 2))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.seg edge_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_36 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ (pos_i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ ((0 : Int) <= pos_i) ” &&
  “ (pos_i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((heap_pos + (pos_i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg heap_pos (pos_i + 1) n)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_37 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (heap_capacity_2 : Int) (heap_size : Int) (pos_i : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_cost : Int) (heap_vertex : Int) (heap_pos : Int) ,
forall (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (heap_size = (0 : Int))) (PreH11 : ((0 : Int) <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
  ** (intArray.undef_seg heap_pos pos_i n)
|--
  “ (pos_i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ ((0 : Int) <= pos_i) ” &&
  “ (pos_i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((lowcost + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lowcost (0 : Int) (0 : Int) n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (intArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (intArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (intArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))

noncomputable def prim_forward_star_heap_partial_solve_wit_38_pure : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (heap_capacity_2 <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (heap_size >= INT_MIN)) (PreH6 : (heap_capacity_2 >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m) + 2) < INT_MAX)) (PreH13 : (((4 * m) + 6) < INT_MAX)) (PreH14 : (((2 * m) + 2) <= 100000)) (PreH15 : (src = (0 : Int))) (PreH16 : (heap_capacity_2 = ((2 * m) + 2))) (PreH17 : (heap_size = (0 : Int))) (PreH18 : (queue_map_empty = partial_map_empty)) (PreH19 : (partial_map_absent queue_map_empty src)) (PreH20 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH28 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
)

noncomputable def prim_forward_star_heap_partial_solve_wit_38_pure_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (heap_capacity_2 <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (heap_size >= INT_MIN)) (PreH6 : (heap_capacity_2 >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m) + 2) < INT_MAX)) (PreH13 : (((4 * m) + 6) < INT_MAX)) (PreH14 : (((2 * m) + 2) <= 100000)) (PreH15 : (src = (0 : Int))) (PreH16 : (heap_capacity_2 = ((2 * m) + 2))) (PreH17 : (heap_size = (0 : Int))) (PreH18 : (queue_map_empty = partial_map_empty)) (PreH19 : (partial_map_absent queue_map_empty src)) (PreH20 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH28 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”

noncomputable def prim_forward_star_heap_partial_solve_wit_38_aux : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (queue_map_initial : partial_map) (heap_capacity_2 : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : (heap_size = (0 : Int))) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src)) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g)) (PreH17 : (PrimEnv g src)) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size < heap_capacity_2) ” &&
  “ (heap_capacity_2 <= heap_capacity) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ (partial_map_absent queue_map_empty (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ (queue_map_empty = partial_map_empty) ” &&
  “ (partial_map_absent queue_map_empty src) ” &&
  “ (prim_queue_map_initial queue_map_empty queue_map_initial src (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))

noncomputable def prim_forward_star_heap_partial_solve_wit_38 : Prop := prim_forward_star_heap_partial_solve_wit_38_pure -> prim_forward_star_heap_partial_solve_wit_38_aux

noncomputable def prim_forward_star_heap_partial_solve_wit_39_pure : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (chosen < n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (heap_capacity_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (heap_size >= INT_MIN)) (PreH7 : (chosen >= INT_MIN)) (PreH8 : (heap_capacity_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (chosen < n)) (PreH12 : (heap_size > (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (((2 * m) + 2) < INT_MAX)) (PreH17 : (((4 * m) + 6) < INT_MAX)) (PreH18 : (((2 * m) + 2) <= 100000)) (PreH19 : (src = (0 : Int))) (PreH20 : (heap_capacity_2 = ((2 * m) + 2))) (PreH21 : ((0 : Int) <= chosen)) (PreH22 : (chosen <= n)) (PreH23 : ((0 : Int) <= heap_size)) (PreH24 : (heap_size <= heap_capacity_2)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH28 : (array_graph n m lf lt lw g)) (PreH29 : (PrimEnv g src)) (PreH30 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH31 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH32 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH33 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
)

noncomputable def prim_forward_star_heap_partial_solve_wit_39_pure_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (heap_capacity_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (heap_size >= INT_MIN)) (PreH7 : (chosen >= INT_MIN)) (PreH8 : (heap_capacity_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (chosen < n)) (PreH12 : (heap_size > (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (((2 * m) + 2) < INT_MAX)) (PreH17 : (((4 * m) + 6) < INT_MAX)) (PreH18 : (((2 * m) + 2) <= 100000)) (PreH19 : (src = (0 : Int))) (PreH20 : (heap_capacity_2 = ((2 * m) + 2))) (PreH21 : ((0 : Int) <= chosen)) (PreH22 : (chosen <= n)) (PreH23 : ((0 : Int) <= heap_size)) (PreH24 : (heap_size <= heap_capacity_2)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH28 : (array_graph n m lf lt lw g)) (PreH29 : (PrimEnv g src)) (PreH30 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH31 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH32 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH33 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (intArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”

noncomputable def prim_forward_star_heap_partial_solve_wit_39_aux : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (s : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (chosen < n)) (PreH2 : (heap_size > (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m) + 2) < INT_MAX)) (PreH7 : (((4 * m) + 6) < INT_MAX)) (PreH8 : (((2 * m) + 2) <= 100000)) (PreH9 : (src = (0 : Int))) (PreH10 : (heap_capacity_2 = ((2 * m) + 2))) (PreH11 : ((0 : Int) <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g)) (PreH19 : (PrimEnv g src)) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X)) (PreH23 : ((chosen < n) -> (heap_size > (0 : Int)))) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (1 <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ (heap_capacity_2 <= heap_capacity) ” &&
  “ (chosen < n) ” &&
  “ (heap_size > (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ ((chosen < n) -> (heap_size > (0 : Int))) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)

noncomputable def prim_forward_star_heap_partial_solve_wit_39 : Prop := prim_forward_star_heap_partial_solve_wit_39_pure -> prim_forward_star_heap_partial_solve_wit_39_aux

noncomputable def prim_forward_star_heap_partial_solve_wit_40 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge < (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((to_new + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** (intArray.missing_i to_new current_edge (0 : Int) (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_41 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (current_edge < (2 * m))) (PreH2 : ((0 : Int) <= current_edge)) (PreH3 : (current_edge ≠ (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m) + 2) < INT_MAX)) (PreH8 : (((4 * m) + 6) < INT_MAX)) (PreH9 : (((2 * m) + 2) <= 100000)) (PreH10 : (src = (0 : Int))) (PreH11 : (heap_capacity_2 = ((2 * m) + 2))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : ((0 : Int) <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : ((0 : Int) <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g)) (PreH23 : (PrimEnv g src)) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((weight_new + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.missing_i weight_new current_edge (0 : Int) (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_42 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH2 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH3 : (current_edge < (2 * m))) (PreH4 : ((0 : Int) <= current_edge)) (PreH5 : (current_edge ≠ (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : ((0 : Int) <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((visited + ((Znth current_edge l_to_new (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int))))
  ** (intArray.missing_i visited (Znth current_edge l_to_new (0 : Int)) (0 : Int) n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_43 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH2 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH3 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH4 : (current_edge < (2 * m))) (PreH5 : ((0 : Int) <= current_edge)) (PreH6 : (current_edge ≠ (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m) + 2) < INT_MAX)) (PreH11 : (((4 * m) + 6) < INT_MAX)) (PreH12 : (((2 * m) + 2) <= 100000)) (PreH13 : (src = (0 : Int))) (PreH14 : (heap_capacity_2 = ((2 * m) + 2))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : ((0 : Int) <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : ((0 : Int) <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g)) (PreH26 : (PrimEnv g src)) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((lowcost + ((Znth current_edge l_to_new (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int))))
  ** (intArray.missing_i lowcost (Znth current_edge l_to_new (0 : Int)) (0 : Int) n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_44 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int))) ” &&
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((lowcost + ((Znth current_edge l_to_new (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lowcost (Znth current_edge l_to_new (0 : Int)) (0 : Int) n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_45 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int))) ” &&
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((edge_parent + ((Znth current_edge l_to_new (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i edge_parent (Znth current_edge l_to_new (0 : Int)) (0 : Int) n l_edge_parent_cur)
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_46_pure : Prop :=
  (
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int))) ” &&
  “ (((2 * m) + 2) <= heap_capacity) ” &&
  “ (heap_size < ((2 * m) + 2)) ”
) ∨
(
forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new (0 : Int)) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new (0 : Int)) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH20 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH21 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH22 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH23 : (current_edge < (2 * m))) (PreH24 : ((0 : Int) <= current_edge)) (PreH25 : (current_edge ≠ (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m) + 2) < INT_MAX)) (PreH30 : (((4 * m) + 6) < INT_MAX)) (PreH31 : (((2 * m) + 2) <= 100000)) (PreH32 : (src = (0 : Int))) (PreH33 : (heap_capacity_2 = ((2 * m) + 2))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : ((0 : Int) <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : ((0 : Int) <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g)) (PreH45 : (PrimEnv g src)) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (heap_size < ((2 * m) + 2)) ” &&
  “ (((2 * m) + 2) <= heap_capacity) ” &&
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int))) ”
)

noncomputable def prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_1 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new (0 : Int)) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new (0 : Int)) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH20 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH21 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH22 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH23 : (current_edge < (2 * m))) (PreH24 : ((0 : Int) <= current_edge)) (PreH25 : (current_edge ≠ (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m) + 2) < INT_MAX)) (PreH30 : (((4 * m) + 6) < INT_MAX)) (PreH31 : (((2 * m) + 2) <= 100000)) (PreH32 : (src = (0 : Int))) (PreH33 : (heap_capacity_2 = ((2 * m) + 2))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : ((0 : Int) <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : ((0 : Int) <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g)) (PreH45 : (PrimEnv g src)) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (heap_size < ((2 * m) + 2)) ”

noncomputable def prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_2 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new (0 : Int)) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new (0 : Int)) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH20 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH21 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH22 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH23 : (current_edge < (2 * m))) (PreH24 : ((0 : Int) <= current_edge)) (PreH25 : (current_edge ≠ (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m) + 2) < INT_MAX)) (PreH30 : (((4 * m) + 6) < INT_MAX)) (PreH31 : (((2 * m) + 2) <= 100000)) (PreH32 : (src = (0 : Int))) (PreH33 : (heap_capacity_2 = ((2 * m) + 2))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : ((0 : Int) <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : ((0 : Int) <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g)) (PreH45 : (PrimEnv g src)) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”

noncomputable def prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_3 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new (0 : Int)) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new (0 : Int)) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH20 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH21 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH22 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH23 : (current_edge < (2 * m))) (PreH24 : ((0 : Int) <= current_edge)) (PreH25 : (current_edge ≠ (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m) + 2) < INT_MAX)) (PreH30 : (((4 * m) + 6) < INT_MAX)) (PreH31 : (((2 * m) + 2) <= 100000)) (PreH32 : (src = (0 : Int))) (PreH33 : (heap_capacity_2 = ((2 * m) + 2))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : ((0 : Int) <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : ((0 : Int) <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g)) (PreH45 : (PrimEnv g src)) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (intArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (intArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (intArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (intArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (intArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int))) ”

noncomputable def prim_forward_star_heap_partial_solve_wit_46_aux : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size < heap_capacity_2) ” &&
  “ (heap_capacity_2 <= heap_capacity) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) < (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int))) ” &&
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** (intArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)

noncomputable def prim_forward_star_heap_partial_solve_wit_46 : Prop := prim_forward_star_heap_partial_solve_wit_46_pure -> prim_forward_star_heap_partial_solve_wit_46_aux

noncomputable def prim_forward_star_heap_partial_solve_wit_47 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_cur : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_lowcost_next : (List Int)) (l_edge_parent_next : (List Int)) (queue_map_before : partial_map) (queue_map_cur_2 : partial_map) (queue_map_next : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (heap_size : Int) (chosen : Int) (cur_edge : Int) (to_node : Int) (edge_weight : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m) + 2) < INT_MAX)) (PreH5 : (((4 * m) + 6) < INT_MAX)) (PreH6 : (((2 * m) + 2) <= 100000)) (PreH7 : (src = (0 : Int))) (PreH8 : (heap_capacity_2 = ((2 * m) + 2))) (PreH9 : ((0 : Int) <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : ((0 : Int) <= selected)) (PreH14 : (selected < n)) (PreH15 : ((0 : Int) <= cur_edge)) (PreH16 : (cur_edge < (2 * m))) (PreH17 : ((0 : Int) <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Int) (to_node) (l_lowcost_cur) ((0 : Int))))) (PreH22 : (((@Znth Int) (to_node) (((@replace_Znth Int) (selected) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH23 : (current_edge = ((@Znth Int) (cur_edge) (l_link) ((0 : Int))))) (PreH24 : (to_node = ((@Znth Int) (cur_edge) (l_to_new) ((0 : Int))))) (PreH25 : (edge_weight = ((@Znth Int) (cur_edge) (l_weight_new) ((0 : Int))))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g)) (PreH32 : (PrimEnv g src)) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_next)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_next)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size)
|--
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ ((0 : Int) <= cur_edge) ” &&
  “ (cur_edge < (2 * m)) ” &&
  “ ((0 : Int) <= to_node) ” &&
  “ (to_node < n) ” &&
  “ (INT_MIN <= edge_weight) ” &&
  “ (edge_weight <= INT_MAX) ” &&
  “ (edge_weight < ((@Znth Int) (to_node) (l_lowcost_cur) ((0 : Int)))) ” &&
  “ (((@Znth Int) (to_node) (((@replace_Znth Int) (selected) (1) (l_visited))) ((0 : Int))) = (0 : Int)) ” &&
  “ (current_edge = ((@Znth Int) (cur_edge) (l_link) ((0 : Int)))) ” &&
  “ (to_node = ((@Znth Int) (cur_edge) (l_to_new) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (cur_edge) (l_weight_new) ((0 : Int)))) ” &&
  “ (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight))) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((link + (cur_edge * sizeof(INT)))) # Int |-> ((Znth cur_edge l_link (0 : Int))))
  ** (intArray.missing_i link cur_edge (0 : Int) (2 * m) l_link)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_next)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_next)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_48 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH3 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH4 : (current_edge < (2 * m))) (PreH5 : ((0 : Int) <= current_edge)) (PreH6 : (current_edge ≠ (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m) + 2) < INT_MAX)) (PreH11 : (((4 * m) + 6) < INT_MAX)) (PreH12 : (((2 * m) + 2) <= 100000)) (PreH13 : (src = (0 : Int))) (PreH14 : (heap_capacity_2 = ((2 * m) + 2))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : ((0 : Int) <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : ((0 : Int) <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g)) (PreH26 : (PrimEnv g src)) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_link (0 : Int))))
  ** (intArray.missing_i link current_edge (0 : Int) (2 * m) l_link)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_49 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) > (Znth current_edge l_to_new (0 : Int)))) (PreH2 : (current_edge < (2 * m))) (PreH3 : ((0 : Int) <= current_edge)) (PreH4 : (current_edge ≠ (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : ((0 : Int) <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : ((0 : Int) <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g)) (PreH24 : (PrimEnv g src)) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((0 : Int) > (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_link (0 : Int))))
  ** (intArray.missing_i link current_edge (0 : Int) (2 * m) l_link)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_50 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_to_new (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH3 : (current_edge < (2 * m))) (PreH4 : ((0 : Int) <= current_edge)) (PreH5 : (current_edge ≠ (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m) + 2) < INT_MAX)) (PreH10 : (((4 * m) + 6) < INT_MAX)) (PreH11 : (((2 * m) + 2) <= 100000)) (PreH12 : (src = (0 : Int))) (PreH13 : (heap_capacity_2 = ((2 * m) + 2))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : ((0 : Int) <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : ((0 : Int) <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g)) (PreH25 : (PrimEnv g src)) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth current_edge l_to_new (0 : Int)) >= n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_link (0 : Int))))
  ** (intArray.missing_i link current_edge (0 : Int) (2 * m) l_link)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_51 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (current_edge : Int) (selected : Int) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_lowcost_cur : (List Int)) (l_edge_parent_cur : (List Int)) (queue_map_before : partial_map) (queue_map_cur : partial_map) (s : St) (s_after : St) (heap_capacity_2 : Int) (chosen : Int) (heap_size : Int) (min : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((Znth current_edge l_weight_new (0 : Int)) >= (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int)))) (PreH2 : ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int))) (PreH3 : ((Znth current_edge l_to_new (0 : Int)) < n)) (PreH4 : ((0 : Int) <= (Znth current_edge l_to_new (0 : Int)))) (PreH5 : (current_edge < (2 * m))) (PreH6 : ((0 : Int) <= current_edge)) (PreH7 : (current_edge ≠ (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m) + 2) < INT_MAX)) (PreH12 : (((4 * m) + 6) < INT_MAX)) (PreH13 : (((2 * m) + 2) <= 100000)) (PreH14 : (src = (0 : Int))) (PreH15 : (heap_capacity_2 = ((2 * m) + 2))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : ((0 : Int) <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : ((0 : Int) <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g)) (PreH27 : (PrimEnv g src)) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) ,
  (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  “ ((Znth current_edge l_weight_new (0 : Int)) >= (Znth (Znth current_edge l_to_new (0 : Int)) l_lowcost_cur (0 : Int))) ” &&
  “ ((Znth (Znth current_edge l_to_new (0 : Int)) ((@replace_Znth Int) (selected) (1) (l_visited)) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge ≠ (-1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int |-> ((Znth current_edge l_link (0 : Int))))
  ** (intArray.missing_i link current_edge (0 : Int) (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost_cur)
  ** (intArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.undef_full out_u (n - 1))
  ** (intArray.undef_full out_v (n - 1))
  ** (intArray.undef_full out_wt (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full first n l_first)
  ** (intArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_52 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1))) (PreH13 : (mst_idx = (out_i - 1))) (PreH14 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent)) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (prim_state_graph_matches rg s)) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH29 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH30 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (out_i < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i <= n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((edge_parent + (out_i * sizeof(INT)))) # Int |-> ((Znth out_i l_edge_parent (0 : Int))))
  ** (intArray.missing_i edge_parent out_i (0 : Int) n l_edge_parent)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_53 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.missing_i from_new edge_id (0 : Int) (2 * m) l_from_new)
  ** (((from_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_from_new) ((0 : Int)))))
  ** (intArray.missing_i to_new edge_id (0 : Int) (2 * m) l_to_new)
  ** (((to_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_to_new) ((0 : Int)))))
  ** (intArray.missing_i weight_new edge_id (0 : Int) (2 * m) l_weight_new)
  ** (((weight_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_weight_new) ((0 : Int)))))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.missing_i edge_parent out_i (0 : Int) n l_edge_parent)
  ** (((edge_parent + (out_i * sizeof(INT)))) # Int |-> (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= edge_id) ” &&
  “ (edge_id < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((out_u + (mst_idx * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.missing_i from_new edge_id (0 : Int) (2 * m) l_from_new)
  ** (((from_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_from_new) ((0 : Int)))))
  ** (intArray.missing_i to_new edge_id (0 : Int) (2 * m) l_to_new)
  ** (((to_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_to_new) ((0 : Int)))))
  ** (intArray.missing_i weight_new edge_id (0 : Int) (2 * m) l_weight_new)
  ** (((weight_new + (edge_id * sizeof(INT)))) # Int |-> (((@Znth Int) (edge_id) (l_weight_new) ((0 : Int)))))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.missing_i edge_parent out_i (0 : Int) n l_edge_parent)
  ** (((edge_parent + (out_i * sizeof(INT)))) # Int |-> (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_54 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= edge_id) ” &&
  “ (edge_id < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((to_new + (edge_id * sizeof(INT)))) # Int |-> ((Znth edge_id l_to_new (0 : Int))))
  ** (intArray.missing_i to_new edge_id (0 : Int) (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_55 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= edge_id) ” &&
  “ (edge_id < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((out_v + (mst_idx * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_56 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= edge_id) ” &&
  “ (edge_id < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((weight_new + (edge_id * sizeof(INT)))) # Int |-> ((Znth edge_id l_weight_new (0 : Int))))
  ** (intArray.missing_i weight_new edge_id (0 : Int) (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_57 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (edge_id : Int) (mst_idx : Int) (out_i : Int) (heap_capacity_2 : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : ((0 : Int) <= edge_id)) (PreH2 : (edge_id < (2 * m))) (PreH3 : (mst_idx < (n - 1))) (PreH4 : (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m) + 2) < INT_MAX)) (PreH9 : (((4 * m) + 6) < INT_MAX)) (PreH10 : (((2 * m) + 2) <= 100000)) (PreH11 : (src = (0 : Int))) (PreH12 : (heap_capacity_2 = ((2 * m) + 2))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1))) (PreH16 : (mst_idx = (out_i - 1))) (PreH17 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH18 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH19 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g)) (PreH21 : (PrimEnv g src)) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH25 : (growing_subgraph_state g s)) (PreH26 : (visited_matches_state g s l_visited)) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent)) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH30 : (prim_state_graph_matches rg s)) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH32 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH33 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ ((0 : Int) <= edge_id) ” &&
  “ (edge_id < (2 * m)) ” &&
  “ (mst_idx < (n - 1)) ” &&
  “ (edge_id = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i < n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((out_wt + (mst_idx * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out_wt (mst_idx + 1) (n - 1))
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.seg out_v (0 : Int) (mst_idx + 1) (l_out_v ++ ((Znth edge_id l_to_new (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg out_v (mst_idx + 1) (n - 1))
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.seg out_u (0 : Int) (mst_idx + 1) (l_out_u ++ (((@Znth Int) (edge_id) (l_from_new) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.full edge_parent n l_edge_parent)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.undef_seg out_u (mst_idx + 1) (n - 1))
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_partial_solve_wit_58 : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) (queue_map_empty : partial_map) (l_first : (List Int)) (l_link : (List Int)) (l_from_new : (List Int)) (l_to_new : (List Int)) (l_weight_new : (List Int)) (l_lowcost : (List Int)) (l_visited : (List Int)) (l_edge_parent : (List Int)) (l_out_u : (List Int)) (l_out_v : (List Int)) (l_out_wt : (List Int)) (queue_map : partial_map) (s : St) (rg : G) (heap_capacity_2 : Int) (out_i : Int) (mst_idx : Int) (out_u : Int) (out_v : Int) (out_wt : Int) (from_new : Int) (to_new : Int) (weight_new : Int) (first : Int) (link : Int) (lowcost : Int) (visited : Int) (edge_parent : Int) (heap_size : Int) (heap_pos : Int) (heap_vertex : Int) (heap_cost : Int) ,
forall (PreH1 : (out_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m) + 2) < INT_MAX)) (PreH6 : (((4 * m) + 6) < INT_MAX)) (PreH7 : (((2 * m) + 2) <= 100000)) (PreH8 : (src = (0 : Int))) (PreH9 : (heap_capacity_2 = ((2 * m) + 2))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1))) (PreH13 : (mst_idx = (out_i - 1))) (PreH14 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n)))) (PreH15 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n)))) (PreH16 : forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g)) (PreH18 : (PrimEnv g src)) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new)) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link)) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent)) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (prim_state_graph_matches rg s)) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new)) (PreH29 : forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH30 : ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m))))) (PreH31 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.undef_seg out_u mst_idx (n - 1))
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.undef_seg out_v mst_idx (n - 1))
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.undef_seg out_wt mst_idx (n - 1))
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (out_i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= out_i) ” &&
  “ (out_i <= n) ” &&
  “ (mst_idx <= (n - 1)) ” &&
  “ (mst_idx = (out_i - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = n) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (prim_state_graph_matches rg s) ” &&
  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((out_i < n) -> (((0 : Int) <= ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.seg out_u (0 : Int) mst_idx l_out_u)
  ** (intArray.seg out_v (0 : Int) mst_idx l_out_v)
  ** (intArray.seg out_wt (0 : Int) mst_idx l_out_wt)
  ** (intArray.full from_new (2 * m) l_from_new)
  ** (intArray.full to_new (2 * m) l_to_new)
  ** (intArray.full weight_new (2 * m) l_weight_new)
  ** (intArray.full first n l_first)
  ** (intArray.full link (2 * m) l_link)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (intArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)

noncomputable def prim_forward_star_heap_low_level_spec_entail_high_level_spec : Prop :=
  forall (lf : (List Int)) (lt : (List Int)) (lw : (List Int)) (g : G) (src : Int) (from_arr : Int) (to_arr : Int) (weight_arr : Int) (n : Int) (m : Int) ,
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw))
|--
  EX lf_2 : (List Int),
  EX lt_2 : (List Int),
  EX lw_2 : (List Int),
  EX g_2 : G,
  EX src_2 : Int,
  EX X : (Unit -> (St -> Prop)),
  (“ (src_2 = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf_2) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt_2) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw_2) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf_2 lt_2 lw_2 g_2) ” &&
  “ (PrimEnv g_2 src_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X) ”
  &&  (intArray.full from_arr m lf_2)
  ** (intArray.full to_arr m lt_2)
  ** (intArray.full weight_arr m lw_2))
  **
  (ALL retval : Int,
  (EX lru_2 : (List Int), EX lrv_2 : (List Int), EX lrwt_2 : (List Int), EX rg_2 : G, EX r_from_new_2 : Int, EX r_to_new_2 : Int, EX r_weight_new_2 : Int, EX r_first_2 : Int, EX r_link_2 : Int, EX r_lowcost_2 : Int, EX r_visited_2 : Int, EX r_edge_parent_2 : Int, EX r_heap_cost_2 : Int, EX r_heap_vertex_2 : Int, EX r_heap_pos_2 : Int, EX r_heap_size_2 : Int, EX r_queue_map_2 : partial_map, EX l_from_new_ret_2 : (List Int), EX l_to_new_ret_2 : (List Int), EX l_weight_new_ret_2 : (List Int), EX l_first_ret_2 : (List Int), EX l_link_ret_2 : (List Int), EX l_lowcost_ret_2 : (List Int), EX l_visited_ret_2 : (List Int), EX l_edge_parent_ret_2 : (List Int), EX retval_u_2 : Int, EX retval_v_2 : Int, EX retval_wt_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_graph_matches_array n lru_2 lrv_2 lrwt_2 g_2 rg_2) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&((retval # "mst_tree")  ->ₛ "u")) # Ptr |-> (retval_u_2))
  ** (intArray.full retval_u_2 (n - 1) lru_2)
  ** ((&((retval # "mst_tree")  ->ₛ "v")) # Ptr |-> (retval_v_2))
  ** (intArray.full retval_v_2 (n - 1) lrv_2)
  ** ((&((retval # "mst_tree")  ->ₛ "wt")) # Ptr |-> (retval_wt_2))
  ** (intArray.full retval_wt_2 (n - 1) lrwt_2)
  ** (intArray.full from_arr m lf_2)
  ** (intArray.full to_arr m lt_2)
  ** (intArray.full weight_arr m lw_2)
  ** (intArray.full r_from_new_2 (2 * m) l_from_new_ret_2)
  ** (intArray.full r_to_new_2 (2 * m) l_to_new_ret_2)
  ** (intArray.full r_weight_new_2 (2 * m) l_weight_new_ret_2)
  ** (intArray.full r_first_2 n l_first_ret_2)
  ** (intArray.full r_link_2 (2 * m) l_link_ret_2)
  ** (intArray.full r_lowcost_2 n l_lowcost_ret_2)
  ** (intArray.full r_visited_2 n l_visited_ret_2)
  ** (intArray.full r_edge_parent_2 n l_edge_parent_ret_2)
  ** (store_heap r_heap_cost_2 r_heap_vertex_2 r_heap_pos_2 n ((2 * m) + 2) r_queue_map_2 r_heap_size_2))
  -*
  (EX lru : (List Int), EX lrv : (List Int), EX lrwt : (List Int), EX rg : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int), EX retval_u : Int, EX retval_v : Int, EX retval_wt : Int,
  “ (return_is_mst g rg) ” &&
  “ (prim_result_graph_matches_array n lru lrv lrwt g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&((retval # "mst_tree")  ->ₛ "u")) # Ptr |-> (retval_u))
  ** (intArray.full retval_u (n - 1) lru)
  ** ((&((retval # "mst_tree")  ->ₛ "v")) # Ptr |-> (retval_v))
  ** (intArray.full retval_v (n - 1) lrv)
  ** ((&((retval # "mst_tree")  ->ₛ "wt")) # Ptr |-> (retval_wt))
  ** (intArray.full retval_wt (n - 1) lrwt)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.full r_from_new (2 * m) l_from_new_ret)
  ** (intArray.full r_to_new (2 * m) l_to_new_ret)
  ** (intArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (intArray.full r_first n l_first_ret)
  ** (intArray.full r_link (2 * m) l_link_ret)
  ** (intArray.full r_lowcost n l_lowcost_ret)
  ** (intArray.full r_visited n l_visited_ret)
  ** (intArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size)))


structure VC_Correct : Type where
  proof_of_prim_forward_star_heap_safety_wit_1 : prim_forward_star_heap_safety_wit_1
  proof_of_prim_forward_star_heap_safety_wit_2 : prim_forward_star_heap_safety_wit_2
  proof_of_prim_forward_star_heap_safety_wit_3 : prim_forward_star_heap_safety_wit_3
  proof_of_prim_forward_star_heap_safety_wit_4 : prim_forward_star_heap_safety_wit_4
  proof_of_prim_forward_star_heap_safety_wit_5 : prim_forward_star_heap_safety_wit_5
  proof_of_prim_forward_star_heap_safety_wit_6 : prim_forward_star_heap_safety_wit_6
  proof_of_prim_forward_star_heap_safety_wit_7 : prim_forward_star_heap_safety_wit_7
  proof_of_prim_forward_star_heap_safety_wit_8 : prim_forward_star_heap_safety_wit_8
  proof_of_prim_forward_star_heap_safety_wit_9 : prim_forward_star_heap_safety_wit_9
  proof_of_prim_forward_star_heap_safety_wit_10 : prim_forward_star_heap_safety_wit_10
  proof_of_prim_forward_star_heap_safety_wit_11 : prim_forward_star_heap_safety_wit_11
  proof_of_prim_forward_star_heap_safety_wit_12 : prim_forward_star_heap_safety_wit_12
  proof_of_prim_forward_star_heap_safety_wit_13 : prim_forward_star_heap_safety_wit_13
  proof_of_prim_forward_star_heap_safety_wit_14 : prim_forward_star_heap_safety_wit_14
  proof_of_prim_forward_star_heap_safety_wit_15 : prim_forward_star_heap_safety_wit_15
  proof_of_prim_forward_star_heap_safety_wit_16 : prim_forward_star_heap_safety_wit_16
  proof_of_prim_forward_star_heap_safety_wit_17 : prim_forward_star_heap_safety_wit_17
  proof_of_prim_forward_star_heap_safety_wit_18 : prim_forward_star_heap_safety_wit_18
  proof_of_prim_forward_star_heap_safety_wit_19 : prim_forward_star_heap_safety_wit_19
  proof_of_prim_forward_star_heap_safety_wit_20 : prim_forward_star_heap_safety_wit_20
  proof_of_prim_forward_star_heap_safety_wit_21 : prim_forward_star_heap_safety_wit_21
  proof_of_prim_forward_star_heap_safety_wit_22 : prim_forward_star_heap_safety_wit_22
  proof_of_prim_forward_star_heap_safety_wit_23 : prim_forward_star_heap_safety_wit_23
  proof_of_prim_forward_star_heap_safety_wit_24 : prim_forward_star_heap_safety_wit_24
  proof_of_prim_forward_star_heap_safety_wit_25 : prim_forward_star_heap_safety_wit_25
  proof_of_prim_forward_star_heap_safety_wit_26 : prim_forward_star_heap_safety_wit_26
  proof_of_prim_forward_star_heap_safety_wit_27 : prim_forward_star_heap_safety_wit_27
  proof_of_prim_forward_star_heap_safety_wit_28 : prim_forward_star_heap_safety_wit_28
  proof_of_prim_forward_star_heap_safety_wit_29 : prim_forward_star_heap_safety_wit_29
  proof_of_prim_forward_star_heap_safety_wit_30 : prim_forward_star_heap_safety_wit_30
  proof_of_prim_forward_star_heap_safety_wit_31 : prim_forward_star_heap_safety_wit_31
  proof_of_prim_forward_star_heap_safety_wit_32 : prim_forward_star_heap_safety_wit_32
  proof_of_prim_forward_star_heap_safety_wit_33 : prim_forward_star_heap_safety_wit_33
  proof_of_prim_forward_star_heap_safety_wit_34 : prim_forward_star_heap_safety_wit_34
  proof_of_prim_forward_star_heap_safety_wit_35 : prim_forward_star_heap_safety_wit_35
  proof_of_prim_forward_star_heap_safety_wit_36 : prim_forward_star_heap_safety_wit_36
  proof_of_prim_forward_star_heap_safety_wit_37 : prim_forward_star_heap_safety_wit_37
  proof_of_prim_forward_star_heap_safety_wit_38 : prim_forward_star_heap_safety_wit_38
  proof_of_prim_forward_star_heap_safety_wit_39 : prim_forward_star_heap_safety_wit_39
  proof_of_prim_forward_star_heap_safety_wit_40 : prim_forward_star_heap_safety_wit_40
  proof_of_prim_forward_star_heap_safety_wit_41 : prim_forward_star_heap_safety_wit_41
  proof_of_prim_forward_star_heap_safety_wit_42 : prim_forward_star_heap_safety_wit_42
  proof_of_prim_forward_star_heap_safety_wit_43 : prim_forward_star_heap_safety_wit_43
  proof_of_prim_forward_star_heap_safety_wit_44 : prim_forward_star_heap_safety_wit_44
  proof_of_prim_forward_star_heap_safety_wit_45 : prim_forward_star_heap_safety_wit_45
  proof_of_prim_forward_star_heap_safety_wit_46 : prim_forward_star_heap_safety_wit_46
  proof_of_prim_forward_star_heap_safety_wit_47 : prim_forward_star_heap_safety_wit_47
  proof_of_prim_forward_star_heap_safety_wit_48 : prim_forward_star_heap_safety_wit_48
  proof_of_prim_forward_star_heap_safety_wit_49 : prim_forward_star_heap_safety_wit_49
  proof_of_prim_forward_star_heap_safety_wit_50 : prim_forward_star_heap_safety_wit_50
  proof_of_prim_forward_star_heap_safety_wit_51 : prim_forward_star_heap_safety_wit_51
  proof_of_prim_forward_star_heap_safety_wit_52 : prim_forward_star_heap_safety_wit_52
  proof_of_prim_forward_star_heap_safety_wit_53 : prim_forward_star_heap_safety_wit_53
  proof_of_prim_forward_star_heap_safety_wit_54 : prim_forward_star_heap_safety_wit_54
  proof_of_prim_forward_star_heap_safety_wit_55 : prim_forward_star_heap_safety_wit_55
  proof_of_prim_forward_star_heap_safety_wit_56 : prim_forward_star_heap_safety_wit_56
  proof_of_prim_forward_star_heap_safety_wit_57 : prim_forward_star_heap_safety_wit_57
  proof_of_prim_forward_star_heap_safety_wit_58 : prim_forward_star_heap_safety_wit_58
  proof_of_prim_forward_star_heap_safety_wit_59 : prim_forward_star_heap_safety_wit_59
  proof_of_prim_forward_star_heap_safety_wit_60 : prim_forward_star_heap_safety_wit_60
  proof_of_prim_forward_star_heap_safety_wit_61 : prim_forward_star_heap_safety_wit_61
  proof_of_prim_forward_star_heap_safety_wit_62 : prim_forward_star_heap_safety_wit_62
  proof_of_prim_forward_star_heap_safety_wit_63 : prim_forward_star_heap_safety_wit_63
  proof_of_prim_forward_star_heap_safety_wit_64 : prim_forward_star_heap_safety_wit_64
  proof_of_prim_forward_star_heap_safety_wit_65 : prim_forward_star_heap_safety_wit_65
  proof_of_prim_forward_star_heap_safety_wit_66 : prim_forward_star_heap_safety_wit_66
  proof_of_prim_forward_star_heap_safety_wit_67 : prim_forward_star_heap_safety_wit_67
  proof_of_prim_forward_star_heap_safety_wit_68 : prim_forward_star_heap_safety_wit_68
  proof_of_prim_forward_star_heap_safety_wit_69 : prim_forward_star_heap_safety_wit_69
  proof_of_prim_forward_star_heap_safety_wit_70 : prim_forward_star_heap_safety_wit_70
  proof_of_prim_forward_star_heap_safety_wit_71 : prim_forward_star_heap_safety_wit_71
  proof_of_prim_forward_star_heap_safety_wit_72 : prim_forward_star_heap_safety_wit_72
  proof_of_prim_forward_star_heap_safety_wit_73 : prim_forward_star_heap_safety_wit_73
  proof_of_prim_forward_star_heap_safety_wit_74 : prim_forward_star_heap_safety_wit_74
  proof_of_prim_forward_star_heap_safety_wit_75 : prim_forward_star_heap_safety_wit_75
  proof_of_prim_forward_star_heap_safety_wit_76 : prim_forward_star_heap_safety_wit_76
  proof_of_prim_forward_star_heap_safety_wit_77 : prim_forward_star_heap_safety_wit_77
  proof_of_prim_forward_star_heap_safety_wit_78 : prim_forward_star_heap_safety_wit_78
  proof_of_prim_forward_star_heap_safety_wit_79 : prim_forward_star_heap_safety_wit_79
  proof_of_prim_forward_star_heap_safety_wit_80 : prim_forward_star_heap_safety_wit_80
  proof_of_prim_forward_star_heap_safety_wit_81 : prim_forward_star_heap_safety_wit_81
  proof_of_prim_forward_star_heap_safety_wit_82 : prim_forward_star_heap_safety_wit_82
  proof_of_prim_forward_star_heap_safety_wit_83 : prim_forward_star_heap_safety_wit_83
  proof_of_prim_forward_star_heap_safety_wit_84 : prim_forward_star_heap_safety_wit_84
  proof_of_prim_forward_star_heap_safety_wit_85 : prim_forward_star_heap_safety_wit_85
  proof_of_prim_forward_star_heap_safety_wit_86 : prim_forward_star_heap_safety_wit_86
  proof_of_prim_forward_star_heap_safety_wit_87 : prim_forward_star_heap_safety_wit_87
  proof_of_prim_forward_star_heap_safety_wit_88 : prim_forward_star_heap_safety_wit_88
  proof_of_prim_forward_star_heap_safety_wit_89 : prim_forward_star_heap_safety_wit_89
  proof_of_prim_forward_star_heap_safety_wit_90 : prim_forward_star_heap_safety_wit_90
  proof_of_prim_forward_star_heap_safety_wit_91 : prim_forward_star_heap_safety_wit_91
  proof_of_prim_forward_star_heap_safety_wit_92 : prim_forward_star_heap_safety_wit_92
  proof_of_prim_forward_star_heap_safety_wit_93 : prim_forward_star_heap_safety_wit_93
  proof_of_prim_forward_star_heap_safety_wit_94 : prim_forward_star_heap_safety_wit_94
  proof_of_prim_forward_star_heap_safety_wit_95 : prim_forward_star_heap_safety_wit_95
  proof_of_prim_forward_star_heap_safety_wit_96 : prim_forward_star_heap_safety_wit_96
  proof_of_prim_forward_star_heap_safety_wit_97 : prim_forward_star_heap_safety_wit_97
  proof_of_prim_forward_star_heap_safety_wit_98 : prim_forward_star_heap_safety_wit_98
  proof_of_prim_forward_star_heap_safety_wit_99 : prim_forward_star_heap_safety_wit_99
  proof_of_prim_forward_star_heap_partial_solve_wit_1 : prim_forward_star_heap_partial_solve_wit_1
  proof_of_prim_forward_star_heap_partial_solve_wit_2 : prim_forward_star_heap_partial_solve_wit_2
  proof_of_prim_forward_star_heap_partial_solve_wit_3 : prim_forward_star_heap_partial_solve_wit_3
  proof_of_prim_forward_star_heap_partial_solve_wit_4 : prim_forward_star_heap_partial_solve_wit_4
  proof_of_prim_forward_star_heap_partial_solve_wit_5 : prim_forward_star_heap_partial_solve_wit_5
  proof_of_prim_forward_star_heap_partial_solve_wit_6 : prim_forward_star_heap_partial_solve_wit_6
  proof_of_prim_forward_star_heap_partial_solve_wit_7 : prim_forward_star_heap_partial_solve_wit_7
  proof_of_prim_forward_star_heap_partial_solve_wit_8 : prim_forward_star_heap_partial_solve_wit_8
  proof_of_prim_forward_star_heap_partial_solve_wit_9 : prim_forward_star_heap_partial_solve_wit_9
  proof_of_prim_forward_star_heap_partial_solve_wit_10 : prim_forward_star_heap_partial_solve_wit_10
  proof_of_prim_forward_star_heap_partial_solve_wit_11 : prim_forward_star_heap_partial_solve_wit_11
  proof_of_prim_forward_star_heap_partial_solve_wit_12 : prim_forward_star_heap_partial_solve_wit_12
  proof_of_prim_forward_star_heap_partial_solve_wit_13 : prim_forward_star_heap_partial_solve_wit_13
  proof_of_prim_forward_star_heap_partial_solve_wit_14 : prim_forward_star_heap_partial_solve_wit_14
  proof_of_prim_forward_star_heap_partial_solve_wit_15 : prim_forward_star_heap_partial_solve_wit_15
  proof_of_prim_forward_star_heap_partial_solve_wit_16 : prim_forward_star_heap_partial_solve_wit_16
  proof_of_prim_forward_star_heap_partial_solve_wit_17 : prim_forward_star_heap_partial_solve_wit_17
  proof_of_prim_forward_star_heap_partial_solve_wit_18 : prim_forward_star_heap_partial_solve_wit_18
  proof_of_prim_forward_star_heap_partial_solve_wit_19 : prim_forward_star_heap_partial_solve_wit_19
  proof_of_prim_forward_star_heap_partial_solve_wit_20 : prim_forward_star_heap_partial_solve_wit_20
  proof_of_prim_forward_star_heap_partial_solve_wit_21 : prim_forward_star_heap_partial_solve_wit_21
  proof_of_prim_forward_star_heap_partial_solve_wit_22 : prim_forward_star_heap_partial_solve_wit_22
  proof_of_prim_forward_star_heap_partial_solve_wit_23 : prim_forward_star_heap_partial_solve_wit_23
  proof_of_prim_forward_star_heap_partial_solve_wit_24 : prim_forward_star_heap_partial_solve_wit_24
  proof_of_prim_forward_star_heap_partial_solve_wit_25 : prim_forward_star_heap_partial_solve_wit_25
  proof_of_prim_forward_star_heap_partial_solve_wit_26 : prim_forward_star_heap_partial_solve_wit_26
  proof_of_prim_forward_star_heap_partial_solve_wit_27 : prim_forward_star_heap_partial_solve_wit_27
  proof_of_prim_forward_star_heap_partial_solve_wit_28 : prim_forward_star_heap_partial_solve_wit_28
  proof_of_prim_forward_star_heap_partial_solve_wit_29 : prim_forward_star_heap_partial_solve_wit_29
  proof_of_prim_forward_star_heap_partial_solve_wit_30 : prim_forward_star_heap_partial_solve_wit_30
  proof_of_prim_forward_star_heap_partial_solve_wit_31 : prim_forward_star_heap_partial_solve_wit_31
  proof_of_prim_forward_star_heap_partial_solve_wit_32 : prim_forward_star_heap_partial_solve_wit_32
  proof_of_prim_forward_star_heap_partial_solve_wit_33 : prim_forward_star_heap_partial_solve_wit_33
  proof_of_prim_forward_star_heap_partial_solve_wit_34 : prim_forward_star_heap_partial_solve_wit_34
  proof_of_prim_forward_star_heap_partial_solve_wit_35 : prim_forward_star_heap_partial_solve_wit_35
  proof_of_prim_forward_star_heap_partial_solve_wit_36 : prim_forward_star_heap_partial_solve_wit_36
  proof_of_prim_forward_star_heap_partial_solve_wit_37 : prim_forward_star_heap_partial_solve_wit_37
  proof_of_prim_forward_star_heap_partial_solve_wit_38 : prim_forward_star_heap_partial_solve_wit_38
  proof_of_prim_forward_star_heap_partial_solve_wit_39 : prim_forward_star_heap_partial_solve_wit_39
  proof_of_prim_forward_star_heap_partial_solve_wit_40 : prim_forward_star_heap_partial_solve_wit_40
  proof_of_prim_forward_star_heap_partial_solve_wit_41 : prim_forward_star_heap_partial_solve_wit_41
  proof_of_prim_forward_star_heap_partial_solve_wit_42 : prim_forward_star_heap_partial_solve_wit_42
  proof_of_prim_forward_star_heap_partial_solve_wit_43 : prim_forward_star_heap_partial_solve_wit_43
  proof_of_prim_forward_star_heap_partial_solve_wit_44 : prim_forward_star_heap_partial_solve_wit_44
  proof_of_prim_forward_star_heap_partial_solve_wit_45 : prim_forward_star_heap_partial_solve_wit_45
  proof_of_prim_forward_star_heap_partial_solve_wit_46 : prim_forward_star_heap_partial_solve_wit_46
  proof_of_prim_forward_star_heap_partial_solve_wit_47 : prim_forward_star_heap_partial_solve_wit_47
  proof_of_prim_forward_star_heap_partial_solve_wit_48 : prim_forward_star_heap_partial_solve_wit_48
  proof_of_prim_forward_star_heap_partial_solve_wit_49 : prim_forward_star_heap_partial_solve_wit_49
  proof_of_prim_forward_star_heap_partial_solve_wit_50 : prim_forward_star_heap_partial_solve_wit_50
  proof_of_prim_forward_star_heap_partial_solve_wit_51 : prim_forward_star_heap_partial_solve_wit_51
  proof_of_prim_forward_star_heap_partial_solve_wit_52 : prim_forward_star_heap_partial_solve_wit_52
  proof_of_prim_forward_star_heap_partial_solve_wit_53 : prim_forward_star_heap_partial_solve_wit_53
  proof_of_prim_forward_star_heap_partial_solve_wit_54 : prim_forward_star_heap_partial_solve_wit_54
  proof_of_prim_forward_star_heap_partial_solve_wit_55 : prim_forward_star_heap_partial_solve_wit_55
  proof_of_prim_forward_star_heap_partial_solve_wit_56 : prim_forward_star_heap_partial_solve_wit_56
  proof_of_prim_forward_star_heap_partial_solve_wit_57 : prim_forward_star_heap_partial_solve_wit_57
  proof_of_prim_forward_star_heap_partial_solve_wit_58 : prim_forward_star_heap_partial_solve_wit_58
  proof_of_prim_forward_star_heap_entail_wit_1 : prim_forward_star_heap_entail_wit_1
  proof_of_prim_forward_star_heap_entail_wit_2 : prim_forward_star_heap_entail_wit_2
  proof_of_prim_forward_star_heap_entail_wit_3 : prim_forward_star_heap_entail_wit_3
  proof_of_prim_forward_star_heap_entail_wit_4 : prim_forward_star_heap_entail_wit_4
  proof_of_prim_forward_star_heap_entail_wit_5 : prim_forward_star_heap_entail_wit_5
  proof_of_prim_forward_star_heap_entail_wit_6 : prim_forward_star_heap_entail_wit_6
  proof_of_prim_forward_star_heap_entail_wit_7 : prim_forward_star_heap_entail_wit_7
  proof_of_prim_forward_star_heap_entail_wit_8 : prim_forward_star_heap_entail_wit_8
  proof_of_prim_forward_star_heap_entail_wit_9 : prim_forward_star_heap_entail_wit_9
  proof_of_prim_forward_star_heap_entail_wit_10 : prim_forward_star_heap_entail_wit_10
  proof_of_prim_forward_star_heap_entail_wit_11 : prim_forward_star_heap_entail_wit_11
  proof_of_prim_forward_star_heap_entail_wit_12 : prim_forward_star_heap_entail_wit_12
  proof_of_prim_forward_star_heap_entail_wit_13 : prim_forward_star_heap_entail_wit_13
  proof_of_prim_forward_star_heap_entail_wit_14 : prim_forward_star_heap_entail_wit_14
  proof_of_prim_forward_star_heap_entail_wit_15 : prim_forward_star_heap_entail_wit_15
  proof_of_prim_forward_star_heap_entail_wit_16 : prim_forward_star_heap_entail_wit_16
  proof_of_prim_forward_star_heap_entail_wit_17 : prim_forward_star_heap_entail_wit_17
  proof_of_prim_forward_star_heap_entail_wit_18 : prim_forward_star_heap_entail_wit_18
  proof_of_prim_forward_star_heap_entail_wit_19_1 : prim_forward_star_heap_entail_wit_19_1
  proof_of_prim_forward_star_heap_entail_wit_19_2 : prim_forward_star_heap_entail_wit_19_2
  proof_of_prim_forward_star_heap_entail_wit_19_3 : prim_forward_star_heap_entail_wit_19_3
  proof_of_prim_forward_star_heap_entail_wit_19_4 : prim_forward_star_heap_entail_wit_19_4
  proof_of_prim_forward_star_heap_entail_wit_19_5 : prim_forward_star_heap_entail_wit_19_5
  proof_of_prim_forward_star_heap_entail_wit_19_6 : prim_forward_star_heap_entail_wit_19_6
  proof_of_prim_forward_star_heap_entail_wit_19_7 : prim_forward_star_heap_entail_wit_19_7
  proof_of_prim_forward_star_heap_entail_wit_20 : prim_forward_star_heap_entail_wit_20
  proof_of_prim_forward_star_heap_entail_wit_21_1 : prim_forward_star_heap_entail_wit_21_1
  proof_of_prim_forward_star_heap_entail_wit_21_2 : prim_forward_star_heap_entail_wit_21_2
  proof_of_prim_forward_star_heap_entail_wit_22 : prim_forward_star_heap_entail_wit_22
  proof_of_prim_forward_star_heap_entail_wit_23 : prim_forward_star_heap_entail_wit_23
  proof_of_prim_forward_star_heap_return_wit_1 : prim_forward_star_heap_return_wit_1
  proof_of_prim_forward_star_heap_partial_solve_wit_38_pure : prim_forward_star_heap_partial_solve_wit_38_pure
  proof_of_prim_forward_star_heap_partial_solve_wit_39_pure : prim_forward_star_heap_partial_solve_wit_39_pure
  proof_of_prim_forward_star_heap_partial_solve_wit_46_pure : prim_forward_star_heap_partial_solve_wit_46_pure
  proof_of_prim_forward_star_heap_low_level_spec_entail_high_level_spec : prim_forward_star_heap_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal
