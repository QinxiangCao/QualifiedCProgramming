import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal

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
open Kosaraju
open SumLib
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

noncomputable def dfs1_safety_wit_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs1_safety_wit_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u radj_row_l (0 : Int))))
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def dfs1_safety_wit_3 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u radj_row_l (0 : Int))))
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs1_safety_wit_4 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH5 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH6 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH7 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH8 : (lo = (csr_lo (u) (radj_row_l)))) (PreH9 : (hi = (csr_hi (u) (radj_row_l)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= i)) (PreH12 : (i < hi)) (PreH13 : (hi <= (m_of (radj_row_l)))) (PreH14 : ((0 : Int) <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : ((0 : Int) <= timer_m)) (PreH18 : (timer_m <= (count_nonzero (vis1_m)))) (PreH19 : (timer_m < n)) (PreH20 : (timer_v <= timer_m)) (PreH21 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH22 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH23 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH24 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH25 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH26 : ((0 : Int) <= v)) (PreH27 : (v < n)) (PreH28 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs1_safety_wit_5 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dfs1_safety_wit_6 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs1_safety_wit_7 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dfs1_safety_wit_8 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs1_safety_wit_9 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full fin n ((@replace_Znth Int) (timer_m) (u) (fin_m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((timer_m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (timer_m + 1)) ”

noncomputable def dfs1_safety_wit_10 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full fin n ((@replace_Znth Int) (timer_m) (u) (fin_m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs1_entail_wit_1 : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX timer_m : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u radj_row_l (0 : Int)) = (csr_lo (u) (radj_row_l))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u radj_row_l (0 : Int))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) <= (Znth u radj_row_l (0 : Int))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) <= (Znth (u + 1) radj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  TT && emp 
|--
  “ (dfs1_active_timer_surplus vis1_l ((@replace_Znth Int) (u) (1) (vis1_l)) timer_v timer_v) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis1_l))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (u) (((@replace_Znth Int) (u) (1) (vis1_l))) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((timer_v + 1) <= (count_nonzero (((@replace_Znth Int) (u) (1) (vis1_l))))) ” &&
  “ (timer_v <= (count_nonzero (((@replace_Znth Int) (u) (1) (vis1_l))))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) <= (m_of (radj_row_l))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) <= (Znth (u + 1) radj_row_l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth u radj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) = (csr_hi (u) (radj_row_l))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) = (csr_lo (u) (radj_row_l))) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (((@replace_Znth Int) (u) (1) (vis1_l))) (fin_l) (timer_v)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l (0 : Int)))) X) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l timer_v u) ” &&
  “ (dfs1_finish_prefix_marked fin_l ((@replace_Znth Int) (u) (1) (vis1_l)) timer_v n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l timer_v) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l) ”
  &&  emp
)

noncomputable def dfs1_entail_wit_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (dfs1_active_timer_surplus vis1_l ((@replace_Znth Int) (u) (1) (vis1_l)) timer_v timer_v)

noncomputable def dfs1_entail_wit_1_split_goal_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis1_l))) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs1_entail_wit_1_split_goal_3 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (((@Znth Int) (u) (((@replace_Znth Int) (u) (1) (vis1_l))) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs1_entail_wit_1_split_goal_4 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((timer_v + 1) <= (count_nonzero (((@replace_Znth Int) (u) (1) (vis1_l)))))

noncomputable def dfs1_entail_wit_1_split_goal_5 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (timer_v <= (count_nonzero (((@replace_Znth Int) (u) (1) (vis1_l)))))

noncomputable def dfs1_entail_wit_1_split_goal_6 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((Znth (u + 1) radj_row_l (0 : Int)) <= (m_of (radj_row_l)))

noncomputable def dfs1_entail_wit_1_split_goal_7 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((Znth u radj_row_l (0 : Int)) <= (Znth (u + 1) radj_row_l (0 : Int)))

noncomputable def dfs1_entail_wit_1_split_goal_8 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((0 : Int) <= (Znth u radj_row_l (0 : Int)))

noncomputable def dfs1_entail_wit_1_split_goal_9 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((Znth (u + 1) radj_row_l (0 : Int)) = (csr_hi (u) (radj_row_l)))

noncomputable def dfs1_entail_wit_1_split_goal_10 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((Znth u radj_row_l (0 : Int)) = (csr_lo (u) (radj_row_l)))

noncomputable def dfs1_entail_wit_1_split_goal_11 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (((@replace_Znth Int) (u) (1) (vis1_l))) (fin_l) (timer_v)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l (0 : Int)))) X)

noncomputable def dfs1_entail_wit_1_split_goal_12 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (dfs1_active_sequence_extension g vis1_l fin_l timer_v ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l timer_v u)

noncomputable def dfs1_entail_wit_1_split_goal_13 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (dfs1_finish_prefix_marked fin_l ((@replace_Znth Int) (u) (1) (vis1_l)) timer_v n)

noncomputable def dfs1_entail_wit_1_split_goal_14 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (dfs1_sequence_state_ready g radj_col_l radj_row_l ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l timer_v)

noncomputable def dfs1_entail_wit_1_split_goal_15 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (csr_wf1 g radj_col_l radj_row_l ((@replace_Znth Int) (u) (1) (vis1_l)) fin_l)

noncomputable def dfs1_entail_wit_2 : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ” &&
  “ ((0 : Int) <= (Znth i radj_col_l (0 : Int))) ” &&
  “ ((Znth i radj_col_l (0 : Int)) < n) ” &&
  “ ((Znth i radj_col_l (0 : Int)) = ((@Znth Int) (i) (radj_col_l) ((0 : Int)))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  TT && emp 
|--
  “ ((Znth i radj_col_l (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i radj_col_l (0 : Int))) ”
  &&  emp
)

noncomputable def dfs1_entail_wit_2_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  ((Znth i radj_col_l (0 : Int)) < n)

noncomputable def dfs1_entail_wit_2_split_goal_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  ((0 : Int) <= (Znth i radj_col_l (0 : Int)))

noncomputable def dfs1_entail_wit_3_1 : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX timer_m_2 : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m_2) ” &&
  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ” &&
  “ (timer_m_2 < n) ” &&
  “ (timer_v <= timer_m_2) ” &&
  “ ((timer_m_2 + 1) <= (count_nonzero (vis1_m_2))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m_2)
  ** (intArray.full fin n fin_m_2)
  ** ((timer_p) # Int |-> (timer_m_2))
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  TT && emp 
|--
  “ (dfs1_active_timer_surplus vis1_l vis1_l_ timer_v timer_v_) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (u) (vis1_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((timer_v_ + 1) <= (count_nonzero (vis1_l_))) ” &&
  “ (timer_v_ < n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u) ”
  &&  emp
)

noncomputable def dfs1_entail_wit_3_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (dfs1_active_timer_surplus vis1_l vis1_l_ timer_v timer_v_)

noncomputable def dfs1_entail_wit_3_1_split_goal_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs1_entail_wit_3_1_split_goal_3 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (((@Znth Int) (u) (vis1_l_) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs1_entail_wit_3_1_split_goal_4 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  ((timer_v_ + 1) <= (count_nonzero (vis1_l_)))

noncomputable def dfs1_entail_wit_3_1_split_goal_5 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (timer_v_ < n)

noncomputable def dfs1_entail_wit_3_1_split_goal_6 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X)

noncomputable def dfs1_entail_wit_3_1_split_goal_7 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1)))) ( Unit.unit )) X)) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH14 : (csr1_faithful g radj_col_l radj_row_l)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : ((0 : Int) <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : ((0 : Int) <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : ((0 : Int) <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH34 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH37 : ((0 : Int) <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u)

noncomputable def dfs1_entail_wit_3_2 : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX timer_m_2 : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m_2) ” &&
  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ” &&
  “ (timer_m_2 < n) ” &&
  “ (timer_v <= timer_m_2) ” &&
  “ ((timer_m_2 + 1) <= (count_nonzero (vis1_m_2))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m_2)
  ** (intArray.full fin n fin_m_2)
  ** ((timer_p) # Int |-> (timer_m_2))
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ”
  &&  emp
)

noncomputable def dfs1_entail_wit_3_2_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X)

noncomputable def dfs1_return_wit_1 : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full fin n ((@replace_Znth Int) (timer_m) (u) (fin_m)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** ((timer_p) # Int |-> ((timer_m + 1)))
|--
  EX vis1_l_ : (List Int), EX fin_l_ : (List Int), EX timer_v_ : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_) ” &&
  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u) ” &&
  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ ((0 : Int) <= timer_v_) ” &&
  “ (timer_v_ <= (count_nonzero (vis1_l_))) ” &&
  “ (timer_v <= timer_v_) ” &&
  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  TT && emp 
|--
  “ (dfs1_timer_surplus_preserved vis1_l vis1_m timer_v (timer_m + 1)) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (((@replace_Znth Int) (timer_m) (u) (fin_m))) ((timer_m + 1))) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ (dfs1_finish_prefix_marked ((@replace_Znth Int) (timer_m) (u) (fin_m)) vis1_m (timer_m + 1) n) ” &&
  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m)) (timer_m + 1) u) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m)) (timer_m + 1)) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m))) ”
  &&  emp
)

noncomputable def dfs1_return_wit_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (dfs1_timer_surplus_preserved vis1_l vis1_m timer_v (timer_m + 1))

noncomputable def dfs1_return_wit_1_split_goal_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (((@replace_Znth Int) (timer_m) (u) (fin_m))) ((timer_m + 1))) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X)

noncomputable def dfs1_return_wit_1_split_goal_3 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (dfs1_finish_prefix_marked ((@replace_Znth Int) (timer_m) (u) (fin_m)) vis1_m (timer_m + 1) n)

noncomputable def dfs1_return_wit_1_split_goal_4 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m)) (timer_m + 1) u)

noncomputable def dfs1_return_wit_1_split_goal_5 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m)) (timer_m + 1))

noncomputable def dfs1_return_wit_1_split_goal_6 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (csr_wf1 g radj_col_l radj_row_l vis1_m ((@replace_Znth Int) (timer_m) (u) (fin_m)))

noncomputable def dfs1_partial_solve_wit_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v) ” &&
  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v) ” &&
  “ (timer_v <= (count_nonzero (vis1_l))) ” &&
  “ (timer_v < n) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vis1 u (0 : Int) n vis1_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))

noncomputable def dfs1_partial_solve_wit_2 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v) ” &&
  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v) ” &&
  “ (timer_v <= (count_nonzero (vis1_l))) ” &&
  “ (timer_v < n) ”
  &&  (((radj_row + (u * sizeof(INT)))) # Int |-> ((Znth u radj_row_l (0 : Int))))
  ** (intArray.missing_i radj_row u (0 : Int) (n + 1) radj_row_l)
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))

noncomputable def dfs1_partial_solve_wit_3 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v)) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH11 : ((0 : Int) <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)) ,
  (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v) ” &&
  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v) ” &&
  “ (timer_v <= (count_nonzero (vis1_l))) ” &&
  “ (timer_v < n) ”
  &&  (((radj_row + ((u + 1) * sizeof(INT)))) # Int |-> ((Znth (u + 1) radj_row_l (0 : Int))))
  ** (intArray.missing_i radj_row (u + 1) (0 : Int) (n + 1) radj_row_l)
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))

noncomputable def dfs1_partial_solve_wit_4 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (i < hi) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ”
  &&  (((radj_col + (i * sizeof(INT)))) # Int |-> ((Znth i radj_col_l (0 : Int))))
  ** (intArray.missing_i radj_col i (0 : Int) (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))

noncomputable def dfs1_partial_solve_wit_5 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH2 : (csr1_faithful g radj_col_l radj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH5 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH6 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH7 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH8 : (lo = (csr_lo (u) (radj_row_l)))) (PreH9 : (hi = (csr_hi (u) (radj_row_l)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= i)) (PreH12 : (i < hi)) (PreH13 : (hi <= (m_of (radj_row_l)))) (PreH14 : ((0 : Int) <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : ((0 : Int) <= timer_m)) (PreH18 : (timer_m <= (count_nonzero (vis1_m)))) (PreH19 : (timer_m < n)) (PreH20 : (timer_v <= timer_m)) (PreH21 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH22 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH23 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH24 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH25 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH26 : ((0 : Int) <= v)) (PreH27 : (v < n)) (PreH28 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int)))) ”
  &&  (((vis1 + (v * sizeof(INT)))) # Int |-> ((Znth v vis1_m (0 : Int))))
  ** (intArray.missing_i vis1 v (0 : Int) n vis1_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))

noncomputable def dfs1_partial_solve_wit_6_pure : Prop :=
  (
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1))))) X) ”
) ∨
(
forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (timer_m <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (u <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (timer_m >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (u >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH16 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH17 : (csr1_faithful g radj_col_l radj_row_l)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH21 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH22 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH23 : (lo = (csr_lo (u) (radj_row_l)))) (PreH24 : (hi = (csr_hi (u) (radj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= i)) (PreH27 : (i < hi)) (PreH28 : (hi <= (m_of (radj_row_l)))) (PreH29 : ((0 : Int) <= u)) (PreH30 : (u < n)) (PreH31 : (n <= 2147483646)) (PreH32 : ((0 : Int) <= timer_m)) (PreH33 : (timer_m <= (count_nonzero (vis1_m)))) (PreH34 : (timer_m < n)) (PreH35 : (timer_v <= timer_m)) (PreH36 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH37 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH38 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH39 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH40 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH41 : ((0 : Int) <= v)) (PreH42 : (v < n)) (PreH43 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1))))) X) ”
)

noncomputable def dfs1_partial_solve_wit_6_pure_split_goal_1 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (timer_m <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (u <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (timer_m >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (u >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH16 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH17 : (csr1_faithful g radj_col_l radj_row_l)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH21 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH22 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH23 : (lo = (csr_lo (u) (radj_row_l)))) (PreH24 : (hi = (csr_hi (u) (radj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= i)) (PreH27 : (i < hi)) (PreH28 : (hi <= (m_of (radj_row_l)))) (PreH29 : ((0 : Int) <= u)) (PreH30 : (u < n)) (PreH31 : (n <= 2147483646)) (PreH32 : ((0 : Int) <= timer_m)) (PreH33 : (timer_m <= (count_nonzero (vis1_m)))) (PreH34 : (timer_m < n)) (PreH35 : (timer_v <= timer_m)) (PreH36 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH37 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH38 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH39 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH40 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH41 : ((0 : Int) <= v)) (PreH42 : (v < n)) (PreH43 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1))))) X) ”

noncomputable def dfs1_partial_solve_wit_6_aux : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) (PreH27 : ((0 : Int) <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int))))) ,
  (intArray.full vis1 n vis1_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1))))) X) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (v) (vis1_m) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ ((Znth v vis1_m (0 : Int)) = (0 : Int)) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (i) (radj_col_l) ((0 : Int)))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))

noncomputable def dfs1_partial_solve_wit_6 : Prop := dfs1_partial_solve_wit_6_pure -> dfs1_partial_solve_wit_6_aux

noncomputable def dfs1_partial_solve_wit_7 : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) (vis1_m : (List Int)) (fin_m : (List Int)) (timer_m : Int) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH3 : (csr1_faithful g radj_col_l radj_row_l)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m)) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n)) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u)) (PreH8 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X)) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : ((0 : Int) <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : ((0 : Int) <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m)) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (i >= hi) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ”
  &&  (((fin + (timer_m * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i fin timer_m (0 : Int) n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** ((timer_p) # Int |-> (timer_m))

noncomputable def dfs1_low_level_spec_entail_bind_spec : Prop :=
  forall (B : Type) (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : ((B) -> (KSt -> Prop))) (f : (Unit -> ( MonadLib.MonadErr.M  KSt (B)))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v) ” &&
  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n) ” &&
  “ ((@MonadLib.safeExec KSt (B)) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit (B)) ((dfs_finish (g) (u))) (f)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v) ” &&
  “ (timer_v <= (count_nonzero (vis1_l))) ” &&
  “ (timer_v < n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v)))
|--
  EX g_2 : AdjGraph,
  EX radj_col_l_2 : (List Int),
  EX radj_row_l_2 : (List Int),
  EX vis1_l_2 : (List Int),
  EX fin_l_2 : (List Int),
  EX timer_v_2 : Int,
  EX X_2 : (Unit -> (KSt -> Prop)),
  (“ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2) ” &&
  “ (csr1_faithful g_2 radj_col_l_2 radj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 timer_v_2) ” &&
  “ (dfs1_finish_prefix_marked fin_l_2 vis1_l_2 timer_v_2 n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l_2) (fin_l_2) (timer_v_2)) (dfs_finish (g_2) (u)) X_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v_2) ” &&
  “ (timer_v_2 <= (count_nonzero (vis1_l_2))) ” &&
  “ (timer_v_2 < n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full vis1 n vis1_l_2)
  ** (intArray.full fin n fin_l_2)
  ** ((timer_p) # Int |-> (timer_v_2)))
  **
  (  (EX vis1_l__2 : (List Int), EX fin_l__2 : (List Int), EX timer_v__2 : Int,
  “ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 timer_v__2) ” &&
  “ (dfs1_sequence_extension g_2 vis1_l_2 fin_l_2 timer_v_2 vis1_l__2 fin_l__2 timer_v__2 u) ” &&
  “ (dfs1_finish_prefix_marked fin_l__2 vis1_l__2 timer_v__2 n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l__2) (fin_l__2) (timer_v__2)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X_2) ” &&
  “ ((0 : Int) <= timer_v__2) ” &&
  “ (timer_v__2 <= (count_nonzero (vis1_l__2))) ” &&
  “ (timer_v_2 <= timer_v__2) ” &&
  “ (dfs1_timer_surplus_preserved vis1_l_2 vis1_l__2 timer_v_2 timer_v__2) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l_2) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l__2) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full vis1 n vis1_l__2)
  ** (intArray.full fin n fin_l__2)
  ** ((timer_p) # Int |-> (timer_v__2)))
  -*
  (EX vis1_l_ : (List Int), EX fin_l_ : (List Int), EX timer_v_ : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_) ” &&
  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u) ” &&
  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n) ” &&
  “ ((@MonadLib.safeExec KSt (B)) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt (B))) (f) ( Unit.unit )) X) ” &&
  “ ((0 : Int) <= timer_v_) ” &&
  “ (timer_v_ <= (count_nonzero (vis1_l_))) ” &&
  “ (timer_v <= timer_v_) ” &&
  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))))

noncomputable def dfs1_low_level_spec_entail_high_level_spec : Prop :=
  forall (g : AdjGraph) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_l : (List Int)) (fin_l : (List Int)) (timer_v : Int) (X : (Unit -> (KSt -> Prop))) (u : Int) (n : Int) (radj_col : Int) (radj_row : Int) (vis1 : Int) (fin : Int) (timer_p : Int) ,
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v) ” &&
  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v) ” &&
  “ (timer_v <= (count_nonzero (vis1_l))) ” &&
  “ (timer_v < n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l)
  ** (intArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v)))
|--
  EX g_2 : AdjGraph,
  EX radj_col_l_2 : (List Int),
  EX radj_row_l_2 : (List Int),
  EX vis1_l_2 : (List Int),
  EX fin_l_2 : (List Int),
  EX timer_v_2 : Int,
  EX X_2 : (Unit -> (KSt -> Prop)),
  (“ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2) ” &&
  “ (csr1_faithful g_2 radj_col_l_2 radj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 timer_v_2) ” &&
  “ (dfs1_finish_prefix_marked fin_l_2 vis1_l_2 timer_v_2 n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l_2) (fin_l_2) (timer_v_2)) (dfs_finish (g_2) (u)) X_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer_v_2) ” &&
  “ (timer_v_2 <= (count_nonzero (vis1_l_2))) ” &&
  “ (timer_v_2 < n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full vis1 n vis1_l_2)
  ** (intArray.full fin n fin_l_2)
  ** ((timer_p) # Int |-> (timer_v_2)))
  **
  (  (EX vis1_l__2 : (List Int), EX fin_l__2 : (List Int), EX timer_v__2 : Int,
  “ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 timer_v__2) ” &&
  “ (dfs1_sequence_extension g_2 vis1_l_2 fin_l_2 timer_v_2 vis1_l__2 fin_l__2 timer_v__2 u) ” &&
  “ (dfs1_finish_prefix_marked fin_l__2 vis1_l__2 timer_v__2 n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l__2) (fin_l__2) (timer_v__2)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X_2) ” &&
  “ ((0 : Int) <= timer_v__2) ” &&
  “ (timer_v__2 <= (count_nonzero (vis1_l__2))) ” &&
  “ (timer_v_2 <= timer_v__2) ” &&
  “ (dfs1_timer_surplus_preserved vis1_l_2 vis1_l__2 timer_v_2 timer_v__2) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l_2) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l__2) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full vis1 n vis1_l__2)
  ** (intArray.full fin n fin_l__2)
  ** ((timer_p) # Int |-> (timer_v__2)))
  -*
  (EX vis1_l_ : (List Int), EX fin_l_ : (List Int), EX timer_v_ : Int,
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_) ” &&
  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u) ” &&
  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))))


structure VC_Correct : Type where
  proof_of_dfs1_safety_wit_1 : dfs1_safety_wit_1
  proof_of_dfs1_safety_wit_2 : dfs1_safety_wit_2
  proof_of_dfs1_safety_wit_3 : dfs1_safety_wit_3
  proof_of_dfs1_safety_wit_4 : dfs1_safety_wit_4
  proof_of_dfs1_safety_wit_5 : dfs1_safety_wit_5
  proof_of_dfs1_safety_wit_6 : dfs1_safety_wit_6
  proof_of_dfs1_safety_wit_7 : dfs1_safety_wit_7
  proof_of_dfs1_safety_wit_8 : dfs1_safety_wit_8
  proof_of_dfs1_safety_wit_9 : dfs1_safety_wit_9
  proof_of_dfs1_safety_wit_10 : dfs1_safety_wit_10
  proof_of_dfs1_partial_solve_wit_1 : dfs1_partial_solve_wit_1
  proof_of_dfs1_partial_solve_wit_2 : dfs1_partial_solve_wit_2
  proof_of_dfs1_partial_solve_wit_3 : dfs1_partial_solve_wit_3
  proof_of_dfs1_partial_solve_wit_4 : dfs1_partial_solve_wit_4
  proof_of_dfs1_partial_solve_wit_5 : dfs1_partial_solve_wit_5
  proof_of_dfs1_partial_solve_wit_6 : dfs1_partial_solve_wit_6
  proof_of_dfs1_partial_solve_wit_7 : dfs1_partial_solve_wit_7
  proof_of_dfs1_entail_wit_1 : dfs1_entail_wit_1
  proof_of_dfs1_entail_wit_2 : dfs1_entail_wit_2
  proof_of_dfs1_entail_wit_3_1 : dfs1_entail_wit_3_1
  proof_of_dfs1_entail_wit_3_2 : dfs1_entail_wit_3_2
  proof_of_dfs1_return_wit_1 : dfs1_return_wit_1
  proof_of_dfs1_partial_solve_wit_6_pure : dfs1_partial_solve_wit_6_pure
  proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec
  proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal
