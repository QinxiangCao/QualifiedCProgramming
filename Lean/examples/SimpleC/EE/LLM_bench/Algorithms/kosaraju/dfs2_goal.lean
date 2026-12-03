import SimpleC.SL.LeanPrinterPrelude

import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal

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

noncomputable def dfs2_safety_wit_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_safety_wit_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_safety_wit_3 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def dfs2_safety_wit_4 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_safety_wit_5 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def dfs2_safety_wit_6 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_safety_wit_7 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n0)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH5 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH6 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH7 : ((0 : Int) <= lo)) (PreH8 : (lo <= i)) (PreH9 : (i < hi)) (PreH10 : (hi <= (m_of (fadj_row_l)))) (PreH11 : ((0 : Int) <= u0)) (PreH12 : (u0 < n0)) (PreH13 : ((0 : Int) <= root0)) (PreH14 : (root0 < n0)) (PreH15 : (n0 <= 2147483646)) (PreH16 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH17 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH18 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH20 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < n0)) (PreH25 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs2_safety_wit_8 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_l_)
  ** (intArray.full sid0 n0 sid_l_)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dfs2_safety_wit_9 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_l_)
  ** (intArray.full sid0 n0 sid_l_)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_safety_wit_10 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dfs2_safety_wit_11 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs2_entail_wit_1_1 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  EX vis2_m : (List Int), EX sid_m : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  TT && emp 
|--
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (root) (sid_l) ((0 : Int))))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ (((@Znth Int) (root0) (((@replace_Znth Int) (root0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth root fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth root fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (((@replace_Znth Int) (root0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth (root0 + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((Znth root0 fadj_row_l (0 : Int)) <= (Znth (root0 + 1) fadj_row_l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth root0 fadj_row_l (0 : Int))) ” &&
  “ ((Znth (root0 + 1) fadj_row_l (0 : Int)) = (csr_hi (root0) (fadj_row_l))) ” &&
  “ ((Znth root0 fadj_row_l (0 : Int)) = (csr_lo (root0) (fadj_row_l))) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Int) (root0) (1) (vis2_l))) (((@replace_Znth Int) (root0) ((Znth root0 sid_l (0 : Int))) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (root0) ((Znth root0 fadj_row_l (0 : Int)))) X) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Int) (root0) (1) (vis2_l)) ((@replace_Znth Int) (root0) ((Znth root0 sid_l (0 : Int))) (sid_l))) ”
  &&  emp
)

noncomputable def dfs2_entail_wit_1_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (root) (sid_l) ((0 : Int)))))))

noncomputable def dfs2_entail_wit_1_1_split_goal_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))

noncomputable def dfs2_entail_wit_1_1_split_goal_3 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))))

noncomputable def dfs2_entail_wit_1_1_split_goal_4 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (((@Znth Int) (root0) (((@replace_Znth Int) (root0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_1_1_split_goal_5 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  forall (j : Int), ((((Znth root fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth root fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (((@replace_Znth Int) (root) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs2_entail_wit_1_1_split_goal_6 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (((@Znth Int) (root0) (((@replace_Znth Int) (root0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_1_1_split_goal_7 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((Znth (root0 + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_1_split_goal_8 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((Znth root0 fadj_row_l (0 : Int)) <= (Znth (root0 + 1) fadj_row_l (0 : Int)))

noncomputable def dfs2_entail_wit_1_1_split_goal_9 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((0 : Int) <= (Znth root0 fadj_row_l (0 : Int)))

noncomputable def dfs2_entail_wit_1_1_split_goal_10 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((Znth (root0 + 1) fadj_row_l (0 : Int)) = (csr_hi (root0) (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_1_split_goal_11 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((Znth root0 fadj_row_l (0 : Int)) = (csr_lo (root0) (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_1_split_goal_12 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Int) (root0) (1) (vis2_l))) (((@replace_Znth Int) (root0) ((Znth root0 sid_l (0 : Int))) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (root0) ((Znth root0 fadj_row_l (0 : Int)))) X)

noncomputable def dfs2_entail_wit_1_1_split_goal_13 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Int) (root0) (1) (vis2_l)) ((@replace_Znth Int) (root0) ((Znth root0 sid_l (0 : Int))) (sid_l)))

noncomputable def dfs2_entail_wit_1_2 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  EX vis2_m : (List Int), EX sid_m : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (root) (sid_l) ((0 : Int))))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ (((@Znth Int) (root0) (((@replace_Znth Int) (u0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (u0) (((@replace_Znth Int) (u0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth (u0 + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((Znth u0 fadj_row_l (0 : Int)) <= (Znth (u0 + 1) fadj_row_l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth u0 fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u0 + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((Znth u0 fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l))) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Int) (u0) (1) (vis2_l))) (((@replace_Znth Int) (u0) ((Znth root0 sid_l (0 : Int))) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u0 fadj_row_l (0 : Int)))) X) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Int) (u0) (1) (vis2_l)) ((@replace_Znth Int) (u0) ((Znth root0 sid_l (0 : Int))) (sid_l))) ”
  &&  emp
)

noncomputable def dfs2_entail_wit_1_2_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (root) (sid_l) ((0 : Int)))))))

noncomputable def dfs2_entail_wit_1_2_split_goal_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l))) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))

noncomputable def dfs2_entail_wit_1_2_split_goal_3 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))))

noncomputable def dfs2_entail_wit_1_2_split_goal_4 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (((@Znth Int) (root0) (((@replace_Znth Int) (u0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_1_2_split_goal_5 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (((@replace_Znth Int) (u) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs2_entail_wit_1_2_split_goal_6 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (((@Znth Int) (u0) (((@replace_Znth Int) (u0) (1) (vis2_l))) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_1_2_split_goal_7 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((Znth (u0 + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_2_split_goal_8 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((Znth u0 fadj_row_l (0 : Int)) <= (Znth (u0 + 1) fadj_row_l (0 : Int)))

noncomputable def dfs2_entail_wit_1_2_split_goal_9 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((0 : Int) <= (Znth u0 fadj_row_l (0 : Int)))

noncomputable def dfs2_entail_wit_1_2_split_goal_10 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((Znth (u0 + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_2_split_goal_11 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((Znth u0 fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l)))

noncomputable def dfs2_entail_wit_1_2_split_goal_12 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Int) (u0) (1) (vis2_l))) (((@replace_Znth Int) (u0) ((Znth root0 sid_l (0 : Int))) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u0 fadj_row_l (0 : Int)))) X)

noncomputable def dfs2_entail_wit_1_2_split_goal_13 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Int) (u0) (1) (vis2_l)) ((@replace_Znth Int) (u0) ((Znth root0 sid_l (0 : Int))) (sid_l)))

noncomputable def dfs2_entail_wit_2 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ” &&
  “ ((0 : Int) <= (Znth i fadj_col_l (0 : Int))) ” &&
  “ ((Znth i fadj_col_l (0 : Int)) < n0) ” &&
  “ ((Znth i fadj_col_l (0 : Int)) = ((@Znth Int) (i) (fadj_col_l) ((0 : Int)))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  TT && emp 
|--
  “ ((Znth i fadj_col_l (0 : Int)) < n0) ” &&
  “ ((0 : Int) <= (Znth i fadj_col_l (0 : Int))) ”
  &&  emp
)

noncomputable def dfs2_entail_wit_2_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  ((Znth i fadj_col_l (0 : Int)) < n0)

noncomputable def dfs2_entail_wit_2_split_goal_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  ((0 : Int) <= (Znth i fadj_col_l (0 : Int)))

noncomputable def dfs2_entail_wit_3_1 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_l_)
  ** (intArray.full sid0 n0 sid_l_)
|--
  EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m_2)
  ** (intArray.full sid0 n0 sid_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  TT && emp 
|--
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ (((@Znth Int) (root0) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (u0) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ”
  &&  emp
)

noncomputable def dfs2_entail_wit_3_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))

noncomputable def dfs2_entail_wit_3_1_split_goal_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))

noncomputable def dfs2_entail_wit_3_1_split_goal_3 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))

noncomputable def dfs2_entail_wit_3_1_split_goal_4 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (((@Znth Int) (root0) (vis2_l_) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_3_1_split_goal_5 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_l_) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs2_entail_wit_3_1_split_goal_6 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (((@Znth Int) (u0) (vis2_l_) ((0 : Int))) ≠ (0 : Int))

noncomputable def dfs2_entail_wit_3_1_split_goal_7 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1)))) ( Unit.unit )) X)) (PreH4 : (((@Znth Int) (v) (vis2_l_) ((0 : Int))) ≠ (0 : Int))) (PreH5 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int))))) (PreH6 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_m) ((0 : Int))))))) (PreH7 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_m) ((0 : Int)))))))) (PreH8 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : ((0 : Int) <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : ((0 : Int) <= u0)) (PreH19 : (u0 < n0)) (PreH20 : ((0 : Int) <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH24 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH25 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH26 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH28 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH29 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH30 : ((0 : Int) <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X)

noncomputable def dfs2_entail_wit_3_2 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m_2)
  ** (intArray.full sid0 n0 sid_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  TT && emp 
|--
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ”
  &&  emp
)

noncomputable def dfs2_entail_wit_3_2_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))

noncomputable def dfs2_entail_wit_3_2_split_goal_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X)

noncomputable def dfs2_return_wit_1 : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
|--
  EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ (((@Znth Int) (u0) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_l_)
  ** (intArray.full sid0 n0 sid_l_)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def dfs2_return_wit_1_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X)

noncomputable def dfs2_partial_solve_wit_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vis2 u (0 : Int) n vis2_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)

noncomputable def dfs2_partial_solve_wit_2 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vis2 u (0 : Int) n vis2_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)

noncomputable def dfs2_partial_solve_wit_3 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (((sid + (root * sizeof(INT)))) # Int |-> ((Znth root sid_l (0 : Int))))
  ** (intArray.missing_i sid root (0 : Int) n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)

noncomputable def dfs2_partial_solve_wit_4 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full sid n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (((sid + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i sid u (0 : Int) n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)

noncomputable def dfs2_partial_solve_wit_5 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (((sid + (root * sizeof(INT)))) # Int |-> ((Znth root sid_l (0 : Int))))
  ** (intArray.missing_i sid root (0 : Int) n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)

noncomputable def dfs2_partial_solve_wit_6 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full sid n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (((sid + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i sid u (0 : Int) n sid_l)
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)

noncomputable def dfs2_partial_solve_wit_7 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row u (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)

noncomputable def dfs2_partial_solve_wit_8 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row u (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)

noncomputable def dfs2_partial_solve_wit_9 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (((fadj_row + ((u + 1) * sizeof(INT)))) # Int |-> ((Znth (u + 1) fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row (u + 1) (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)

noncomputable def dfs2_partial_solve_wit_10 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int))) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (((fadj_row + ((u + 1) * sizeof(INT)))) # Int |-> ((Znth (u + 1) fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row (u + 1) (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (intArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)

noncomputable def dfs2_partial_solve_wit_11 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ (i < hi) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (((fadj_col0 + (i * sizeof(INT)))) # Int |-> ((Znth i fadj_col_l (0 : Int))))
  ** (intArray.missing_i fadj_col0 i (0 : Int) (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)

noncomputable def dfs2_partial_solve_wit_12 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : ((adj_verts (g)) = n0)) (PreH4 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH5 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH6 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH7 : ((0 : Int) <= lo)) (PreH8 : (lo <= i)) (PreH9 : (i < hi)) (PreH10 : (hi <= (m_of (fadj_row_l)))) (PreH11 : ((0 : Int) <= u0)) (PreH12 : (u0 < n0)) (PreH13 : ((0 : Int) <= root0)) (PreH14 : (root0 < n0)) (PreH15 : (n0 <= 2147483646)) (PreH16 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH17 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH18 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH20 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v < n0)) (PreH25 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n0) ” &&
  “ (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int)))) ”
  &&  (((vis20 + (v * sizeof(INT)))) # Int |-> ((Znth v vis2_m (0 : Int))))
  ** (intArray.missing_i vis20 v (0 : Int) n0 vis2_m)
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)

noncomputable def dfs2_partial_solve_wit_13_pure : Prop :=
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))))) X) ”
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (root0 <= INT_MAX)) (PreH5 : (u0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n0 <= INT_MAX)) (PreH8 : (v >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (root0 >= INT_MIN)) (PreH12 : (u0 >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n0 >= INT_MIN)) (PreH15 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : ((adj_verts (g)) = n0)) (PreH19 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH20 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH21 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH22 : ((0 : Int) <= lo)) (PreH23 : (lo <= i)) (PreH24 : (i < hi)) (PreH25 : (hi <= (m_of (fadj_row_l)))) (PreH26 : ((0 : Int) <= u0)) (PreH27 : (u0 < n0)) (PreH28 : ((0 : Int) <= root0)) (PreH29 : (root0 < n0)) (PreH30 : (n0 <= 2147483646)) (PreH31 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH32 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH33 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH34 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH36 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH37 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH38 : ((0 : Int) <= v)) (PreH39 : (v < n0)) (PreH40 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))))) X) ”
)

noncomputable def dfs2_partial_solve_wit_13_pure_split_goal_1 : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (root0 <= INT_MAX)) (PreH5 : (u0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n0 <= INT_MAX)) (PreH8 : (v >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (root0 >= INT_MIN)) (PreH12 : (u0 >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n0 >= INT_MIN)) (PreH15 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : ((adj_verts (g)) = n0)) (PreH19 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH20 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH21 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH22 : ((0 : Int) <= lo)) (PreH23 : (lo <= i)) (PreH24 : (i < hi)) (PreH25 : (hi <= (m_of (fadj_row_l)))) (PreH26 : ((0 : Int) <= u0)) (PreH27 : (u0 < n0)) (PreH28 : ((0 : Int) <= root0)) (PreH29 : (root0 < n0)) (PreH30 : (n0 <= 2147483646)) (PreH31 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH32 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH33 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH34 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH35 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH36 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH37 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH38 : ((0 : Int) <= v)) (PreH39 : (v < n0)) (PreH40 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))))) X) ”

noncomputable def dfs2_partial_solve_wit_13_aux : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (X : (Unit -> (KSt -> Prop))) (root0 : Int) (n0 : Int) (u0 : Int) (fadj_col0 : Int) (fadj_row0 : Int) (vis20 : Int) (sid0 : Int) (vis2_m : (List Int)) (sid_m : (List Int)) (i : Int) (lo : Int) (hi : Int) (v : Int) ,
forall (PreH1 : ((Znth v vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X)) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : ((0 : Int) <= u0)) (PreH13 : (u0 < n0)) (PreH14 : ((0 : Int) <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int))) (PreH18 : (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH19 : forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int))) (PreH21 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int))))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int))))))) (PreH23 : forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int)))))))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int))))) ,
  (intArray.full vis20 n0 vis2_m)
  ** (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full sid0 n0 sid_m)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))))) X) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (root0 = root0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (v) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth v vis2_m (0 : Int)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n0) ” &&
  “ (v = ((@Znth Int) (i) (fadj_col_l) ((0 : Int)))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (intArray.full vis20 n0 vis2_m)
  ** (intArray.full sid0 n0 sid_m)

noncomputable def dfs2_partial_solve_wit_13 : Prop := dfs2_partial_solve_wit_13_pure -> dfs2_partial_solve_wit_13_aux

noncomputable def dfs2_low_level_spec_entail_bind_spec : Prop :=
  forall (B : Type) (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root_v : Int) (root0 : Int) (X : ((B) -> (KSt -> Prop))) (f : (Unit -> ( MonadLib.MonadErr.M  KSt (B)))) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt (B)) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit (B)) ((dfs_scc (g) (root) (u))) (f)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l))
|--
  EX g_2 : AdjGraph,
  EX fadj_col_l_2 : (List Int),
  EX fadj_row_l_2 : (List Int),
  EX vis2_l_2 : (List Int),
  EX sid_l_2 : (List Int),
  EX root_v_2 : Int,
  EX X_2 : (Unit -> (KSt -> Prop)),
  EX root0_2 : Int,
  EX n0 : Int,
  EX u0 : Int,
  EX fadj_col0 : Int,
  EX fadj_row0 : Int,
  EX vis20 : Int,
  EX sid0 : Int,
  ((“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v_2)) (dfs_scc (g_2) (root) (u)) X_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0_2 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2))
  ||
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v_2)) (dfs_scc (g_2) (root) (u)) X_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0_2 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2)))
  **
  (  (EX vis2_l__2 : (List Int), EX sid_l__2 : (List Int),
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2) ” &&
  “ ((adj_verts (g_2)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v_2)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X_2) ” &&
  “ (((@Znth Int) (u0) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (w) (sid_l_2) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (root0_2) (sid_l_2) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l_2)
  ** (intArray.full vis20 n0 vis2_l__2)
  ** (intArray.full sid0 n0 sid_l__2))
  -*
  (EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((@MonadLib.safeExec KSt (B)) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt (B))) (f) ( Unit.unit )) X) ” &&
  “ (((@Znth Int) (u) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l_)
  ** (intArray.full sid n sid_l_)))

noncomputable def dfs2_low_level_spec_entail_phase2_spec : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis1_l : (List Int)) (vis2_l : (List Int)) (sid_before_l : (List Int)) (sid_l : (List Int)) (fin_l : (List Int)) (order_l : (List Int)) (timer_v : Int) (k : Int) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (u = root) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (sid_l) ((0 : Int))) = root) ” &&
  “ (sid_l = ((@replace_Znth Int) (root) (root) (sid_before_l))) ” &&
  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l sid_before_l timer_v n k) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l))
|--
  EX g_2 : AdjGraph,
  EX fadj_col_l_2 : (List Int),
  EX fadj_row_l_2 : (List Int),
  EX vis2_l_2 : (List Int),
  EX sid_l_2 : (List Int),
  EX root_v : Int,
  EX X : (Unit -> (KSt -> Prop)),
  EX root0 : Int,
  EX n0 : Int,
  EX u0 : Int,
  EX fadj_col0 : Int,
  EX fadj_row0 : Int,
  EX vis20 : Int,
  EX sid0 : Int,
  ((“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2))
  ||
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2)))
  **
  (  (EX vis2_l__2 : (List Int), EX sid_l__2 : (List Int),
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2) ” &&
  “ ((adj_verts (g_2)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ (((@Znth Int) (u0) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (w) (sid_l_2) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l_2) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l_2)
  ** (intArray.full vis20 n0 vis2_l__2)
  ** (intArray.full sid0 n0 sid_l__2))
  -*
  (EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root root n) ” &&
  “ (dfs2_phase2_post g n vis2_l sid_l vis2_l_ sid_l_ root) ” &&
  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l_ sid_l_ timer_v n (k + 1)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l_)
  ** (intArray.full sid n sid_l_)))

noncomputable def dfs2_low_level_spec_entail_high_level_spec : Prop :=
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (vis2_l : (List Int)) (sid_l : (List Int)) (root : Int) (u : Int) (n : Int) (fadj_col : Int) (fadj_row : Int) (vis2 : Int) (sid : Int) ,
  ((“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (u = root) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l))
  ||
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (vis2_l) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l)))
|--
  EX g_2 : AdjGraph,
  EX fadj_col_l_2 : (List Int),
  EX fadj_row_l_2 : (List Int),
  EX vis2_l_2 : (List Int),
  EX sid_l_2 : (List Int),
  EX root_v : Int,
  EX X : (Unit -> (KSt -> Prop)),
  EX root0 : Int,
  EX n0 : Int,
  EX u0 : Int,
  EX fadj_col0 : Int,
  EX fadj_row0 : Int,
  EX vis20 : Int,
  EX sid0 : Int,
  ((“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (u = root) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2))
  ||
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root0 = root) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis2_l_2) ((0 : Int))) = (0 : Int)) ” &&
  “ (n0 = n) ” &&
  “ (u0 = u) ” &&
  “ (fadj_col0 = fadj_col) ” &&
  “ (fadj_row0 = fadj_row) ” &&
  “ (vis20 = vis2) ” &&
  “ (sid0 = sid) ” &&
  “ (((@Znth Int) (root) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full vis2 n vis2_l_2)
  ** (intArray.full sid n sid_l_2)))
  **
  (  (EX vis2_l__2 : (List Int), EX sid_l__2 : (List Int),
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2) ” &&
  “ ((adj_verts (g_2)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ (((@Znth Int) (u0) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (w) (sid_l_2) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l__2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l_2) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l__2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l_2) ((0 : Int))))))) ”
  &&  (intArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row0 (n0 + 1) fadj_row_l_2)
  ** (intArray.full vis20 n0 vis2_l__2)
  ** (intArray.full sid0 n0 sid_l__2))
  -*
  (EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root u n) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l_)
  ** (intArray.full sid n sid_l_)))


structure VC_Correct : Type where
  proof_of_dfs2_safety_wit_1 : dfs2_safety_wit_1
  proof_of_dfs2_safety_wit_2 : dfs2_safety_wit_2
  proof_of_dfs2_safety_wit_3 : dfs2_safety_wit_3
  proof_of_dfs2_safety_wit_4 : dfs2_safety_wit_4
  proof_of_dfs2_safety_wit_5 : dfs2_safety_wit_5
  proof_of_dfs2_safety_wit_6 : dfs2_safety_wit_6
  proof_of_dfs2_safety_wit_7 : dfs2_safety_wit_7
  proof_of_dfs2_safety_wit_8 : dfs2_safety_wit_8
  proof_of_dfs2_safety_wit_9 : dfs2_safety_wit_9
  proof_of_dfs2_safety_wit_10 : dfs2_safety_wit_10
  proof_of_dfs2_safety_wit_11 : dfs2_safety_wit_11
  proof_of_dfs2_partial_solve_wit_1 : dfs2_partial_solve_wit_1
  proof_of_dfs2_partial_solve_wit_2 : dfs2_partial_solve_wit_2
  proof_of_dfs2_partial_solve_wit_3 : dfs2_partial_solve_wit_3
  proof_of_dfs2_partial_solve_wit_4 : dfs2_partial_solve_wit_4
  proof_of_dfs2_partial_solve_wit_5 : dfs2_partial_solve_wit_5
  proof_of_dfs2_partial_solve_wit_6 : dfs2_partial_solve_wit_6
  proof_of_dfs2_partial_solve_wit_7 : dfs2_partial_solve_wit_7
  proof_of_dfs2_partial_solve_wit_8 : dfs2_partial_solve_wit_8
  proof_of_dfs2_partial_solve_wit_9 : dfs2_partial_solve_wit_9
  proof_of_dfs2_partial_solve_wit_10 : dfs2_partial_solve_wit_10
  proof_of_dfs2_partial_solve_wit_11 : dfs2_partial_solve_wit_11
  proof_of_dfs2_partial_solve_wit_12 : dfs2_partial_solve_wit_12
  proof_of_dfs2_partial_solve_wit_13 : dfs2_partial_solve_wit_13
  proof_of_dfs2_entail_wit_1_1 : dfs2_entail_wit_1_1
  proof_of_dfs2_entail_wit_1_2 : dfs2_entail_wit_1_2
  proof_of_dfs2_entail_wit_2 : dfs2_entail_wit_2
  proof_of_dfs2_entail_wit_3_1 : dfs2_entail_wit_3_1
  proof_of_dfs2_entail_wit_3_2 : dfs2_entail_wit_3_2
  proof_of_dfs2_return_wit_1 : dfs2_return_wit_1
  proof_of_dfs2_partial_solve_wit_13_pure : dfs2_partial_solve_wit_13_pure
  proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec
  proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec
  proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal
