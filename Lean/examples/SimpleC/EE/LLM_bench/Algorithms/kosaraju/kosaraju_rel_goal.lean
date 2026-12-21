import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program
open MonadLib
open Kosaraju
open SumLib
open Kosaraju
open SumLib
open Kosaraju
open SumLib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance kosaraju_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def transpose_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (n : Int) (m : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH9 : (AdjGraphValid g)) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (radj_row_l)) = (n + 1))) (PreH13 : (((@Zlength Int) (pos_l)) = n)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def transpose_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (((Znth v rr_m (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v rr_m (0 : Int)) + 1)) ”
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (((Znth v rr_m (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v rr_m (0 : Int)) + 1)) ”
)

noncomputable def transpose_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (((Znth v rr_m (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def transpose_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ ((INT_MIN) <= ((Znth v rr_m (0 : Int)) + 1)) ”

noncomputable def transpose_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def transpose_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full pos n ((@replace_Znth Int) (v) (sum) (pos_m)))
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** ((( &( "deg" ) )) # Int |-> ((Znth v rr_m (0 : Int))))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
|--
  “ ((sum + (Znth v rr_m (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth v rr_m (0 : Int)))) ”

noncomputable def transpose_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full pos n ((@replace_Znth Int) (v) (sum) (pos_m)))
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth v rr_m (0 : Int)))))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def transpose_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full pos n ((@replace_Znth Int) (v) (sum) (pos_m)))
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth v rr_m (0 : Int)))))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  ((( &( "u" ) )) # Int |->_)
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (n) (sum) (rr_m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def transpose_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def transpose_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "lo" ) )) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def transpose_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (v) ((p + 1)) (pos_m)))
  ** (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def transpose_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (v) ((p + 1)) (pos_m)))
  ** (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def transpose_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def transpose_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (n : Int) (m : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH9 : (AdjGraphValid g)) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (radj_row_l)) = (n + 1))) (PreH13 : (((@Zlength Int) (pos_l)) = n)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
|--
  EX rr_m : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH9 : (AdjGraphValid g)) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (radj_row_l)) = (n + 1))) (PreH13 : (((@Zlength Int) (pos_l)) = n)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (radj_row_l) ((0 : Int))) = (0 : Int))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH9 : (AdjGraphValid g)) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (radj_row_l)) = (n + 1))) (PreH13 : (((@Zlength Int) (pos_l)) = n)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (radj_row_l) ((0 : Int))) = (0 : Int)))

noncomputable def transpose_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (v + 1))) -> (((@Znth Int) (k) (rr_m_2) ((0 : Int))) = (0 : Int))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_l)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (v + 1))) -> (((@Znth Int) (k) (((@replace_Znth Int) (v) ((0 : Int)) (rr_m))) ((0 : Int))) = (0 : Int))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))) = (n + 1)) ”
  &&  emp
)

noncomputable def transpose_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (v + 1))) -> (((@Znth Int) (k) (((@replace_Znth Int) (v) ((0 : Int)) (rr_m))) ((0 : Int))) = (0 : Int)))

noncomputable def transpose_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))) = (n + 1))

noncomputable def transpose_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (transpose_count_ready n (0 : Int) rr_m_2) ” &&
  “ (transpose_count_values n (0 : Int) fadj_col_l rr_m_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= (0 : Int)))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_l)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= (0 : Int)))) ” &&
  “ (transpose_count_values n (0 : Int) fadj_col_l rr_m) ” &&
  “ (transpose_count_ready n (0 : Int) rr_m) ”
  &&  emp
)

noncomputable def transpose_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= (0 : Int))))

noncomputable def transpose_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (transpose_count_values n (0 : Int) fadj_col_l rr_m)

noncomputable def transpose_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (transpose_count_ready n (0 : Int) rr_m)

noncomputable def transpose_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (transpose_count_ready n j rr_m) ” &&
  “ (transpose_count_values n j fadj_col_l rr_m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  TT && emp 
|--
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  ((Znth j fadj_col_l (0 : Int)) < n)

noncomputable def transpose_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  ((0 : Int) <= (Znth j fadj_col_l (0 : Int)))

noncomputable def transpose_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (transpose_count_ready n (j + 1) rr_m_2) ” &&
  “ (transpose_count_values n (j + 1) fadj_col_l rr_m_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= (j + 1)))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_l)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ((0 : Int)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ((0 : Int))) <= (j + 1)))) ” &&
  “ (transpose_count_values n (j + 1) fadj_col_l ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ” &&
  “ (transpose_count_ready n (j + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))) = (n + 1)) ”
  &&  emp
)

noncomputable def transpose_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ((0 : Int)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m))) ((0 : Int))) <= (j + 1))))

noncomputable def transpose_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (transpose_count_values n (j + 1) fadj_col_l ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))

noncomputable def transpose_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (transpose_count_ready n (j + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))

noncomputable def transpose_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))) = (n + 1))

noncomputable def transpose_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int), EX pos_m : (List Int), EX cnt_m : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m (0 : Int) (0 : Int) rr_m_2 cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n (0 : Int) rr_m_2 pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (((0 : Int) < (0 : Int)) -> ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((0 : Int) < n) -> (((0 : Int) + ((@Znth Int) ((0 : Int)) (rr_m_2) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= m))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j >= m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  TT && emp 
|--
  EX cnt_m : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (adj_verts (g))) ” &&
  “ (transpose_prefix_inv (adj_verts (g)) (m_of (fadj_row_l)) (0 : Int) (0 : Int) rr_m cnt_m) ” &&
  “ (transpose_count_values (adj_verts (g)) (m_of (fadj_row_l)) fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets (adj_verts (g)) (0 : Int) rr_m pos_l cnt_m) ” &&
  “ (((0 : Int) < (0 : Int)) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) < (adj_verts (g))) -> (((0 : Int) + ((@Znth Int) ((0 : Int)) (rr_m) ((0 : Int)))) <= (m_of (fadj_row_l)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (adj_verts (g)))) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= (m_of (fadj_row_l))))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full pos n ((@replace_Znth Int) (v) (sum) (pos_m)))
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
|--
  EX rr_m_2 : (List Int), EX pos_m_2 : (List Int), EX cnt_m_2 : (List Int),
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (transpose_prefix_inv n m (v + 1) (sum + (Znth v rr_m (0 : Int))) rr_m_2 cnt_m_2) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m_2) ” &&
  “ (transpose_prefix_offsets n (v + 1) rr_m_2 pos_m_2 cnt_m_2) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (((0 : Int) < (v + 1)) -> ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int))) ” &&
  “ ((0 : Int) <= (sum + (Znth v rr_m (0 : Int)))) ” &&
  “ ((sum + (Znth v rr_m (0 : Int))) <= m) ” &&
  “ (((v + 1) < n) -> (((sum + (Znth v rr_m (0 : Int))) + ((@Znth Int) ((v + 1)) (rr_m_2) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= m))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  TT && emp 
|--
  EX cnt_m_2 : (List Int),
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= (adj_verts (g))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) (sum) (pos_m)))) = (adj_verts (g))) ” &&
  “ (transpose_prefix_inv (adj_verts (g)) (m_of (fadj_row_l)) (v + 1) (sum + (Znth v rr_m (0 : Int))) ((@replace_Znth Int) (v) (sum) (rr_m)) cnt_m_2) ” &&
  “ (transpose_count_values (adj_verts (g)) (m_of (fadj_row_l)) fadj_col_l cnt_m_2) ” &&
  “ (transpose_prefix_offsets (adj_verts (g)) (v + 1) ((@replace_Znth Int) (v) (sum) (rr_m)) ((@replace_Znth Int) (v) (sum) (pos_m)) cnt_m_2) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) (sum) (rr_m)))) = ((adj_verts (g)) + 1)) ” &&
  “ (((0 : Int) < (v + 1)) -> ((csr_lo ((0 : Int)) (((@replace_Znth Int) (v) (sum) (rr_m)))) = (0 : Int))) ” &&
  “ ((0 : Int) <= (sum + (Znth v rr_m (0 : Int)))) ” &&
  “ ((sum + (Znth v rr_m (0 : Int))) <= (m_of (fadj_row_l))) ” &&
  “ (((v + 1) < (adj_verts (g))) -> (((sum + (Znth v rr_m (0 : Int))) + ((@Znth Int) ((v + 1)) (((@replace_Znth Int) (v) (sum) (rr_m))) ((0 : Int)))) <= (m_of (fadj_row_l)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (adj_verts (g)))) -> (((0 : Int) <= ((@Znth Int) (k) (((@replace_Znth Int) (v) (sum) (rr_m))) ((0 : Int)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (v) (sum) (rr_m))) ((0 : Int))) <= (m_of (fadj_row_l))))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (n) (sum) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)
|--
  EX rc_m : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo ((0 : Int)) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (csr_lo ((0 : Int)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  TT && emp 
|--
  “ (transpose_scatter_contents g n (0 : Int) fadj_row_l fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m)) radj_col_l) ” &&
  “ (transpose_scatter_rows n m fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m))) ” &&
  “ (transpose_scatter_inv n m (0 : Int) fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m)) pos_m) ” &&
  “ ((csr_lo ((0 : Int)) (((@replace_Znth Int) (n) (sum) (rr_m)))) = (0 : Int)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (n) (sum) (rr_m)))) = (n + 1)) ” &&
  “ (sum = m) ”
  &&  emp
)

noncomputable def transpose_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (transpose_scatter_contents g n (0 : Int) fadj_row_l fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m)) radj_col_l)

noncomputable def transpose_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (transpose_scatter_rows n m fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m)))

noncomputable def transpose_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (transpose_scatter_inv n m (0 : Int) fadj_col_l ((@replace_Znth Int) (n) (sum) (rr_m)) pos_m)

noncomputable def transpose_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  ((csr_lo ((0 : Int)) (((@replace_Znth Int) (n) (sum) (rr_m)))) = (0 : Int))

noncomputable def transpose_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (n) (sum) (rr_m)))) = (n + 1))

noncomputable def transpose_entail_wit_8_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (sum = m)

noncomputable def transpose_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m (Znth u fadj_row_l (0 : Int)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (Znth u fadj_row_l (0 : Int)) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ (transpose_scatter_contents g n (Znth u fadj_row_l (0 : Int)) fadj_row_l fadj_col_l rr_m rc_m) ” &&
  “ (transpose_scatter_inv n m (Znth u fadj_row_l (0 : Int)) fadj_col_l rr_m pos_m) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= m) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u) (fadj_row_l))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_contents g n (Znth u fadj_row_l (0 : Int)) fadj_row_l fadj_col_l rr_m rc_m)

noncomputable def transpose_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_inv n m (Znth u fadj_row_l (0 : Int)) fadj_col_l rr_m pos_m)

noncomputable def transpose_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth (u + 1) fadj_row_l (0 : Int)) <= m)

noncomputable def transpose_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int)))

noncomputable def transpose_entail_wit_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((0 : Int) <= (Znth u fadj_row_l (0 : Int)))

noncomputable def transpose_entail_wit_9_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u) (fadj_row_l)))

noncomputable def transpose_entail_wit_9_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u) (fadj_row_l)))

noncomputable def transpose_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j < hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j < hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j < hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth j fadj_col_l (0 : Int)) < n)

noncomputable def transpose_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j < hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((0 : Int) <= (Znth j fadj_col_l (0 : Int)))

noncomputable def transpose_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Int) (radj_col_l)) = m)) (PreH16 : (((@Zlength Int) (pos_m)) = n)) (PreH17 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full pos n pos_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= (Znth v pos_m (0 : Int))) ” &&
  “ ((Znth v pos_m (0 : Int)) < (m_of (fadj_row_l))) ” &&
  “ ((Znth v pos_m (0 : Int)) = ((@Znth Int) (v) (pos_m_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Int) (radj_col_l)) = m)) (PreH16 : (((@Zlength Int) (pos_m)) = n)) (PreH17 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ ((Znth v pos_m (0 : Int)) < m) ” &&
  “ ((0 : Int) <= (Znth v pos_m (0 : Int))) ”
  &&  emp
)

noncomputable def transpose_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Int) (radj_col_l)) = m)) (PreH16 : (((@Zlength Int) (pos_m)) = n)) (PreH17 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((Znth v pos_m (0 : Int)) < m)

noncomputable def transpose_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Int) (radj_col_l)) = m)) (PreH16 : (((@Zlength Int) (pos_m)) = n)) (PreH17 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  ((0 : Int) <= (Znth v pos_m (0 : Int)))

noncomputable def transpose_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (v) ((p + 1)) (pos_m)))
  ** (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (j + 1)) ” &&
  “ ((j + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m (j + 1) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (j + 1) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ (transpose_scatter_contents g n (j + 1) fadj_row_l fadj_col_l rr_m ((@replace_Znth Int) (p) (u) (rc_m))) ” &&
  “ (transpose_scatter_inv n m (j + 1) fadj_col_l rr_m ((@replace_Znth Int) (v) ((p + 1)) (pos_m))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((p + 1)) (pos_m)))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((p + 1)) (pos_m)))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (p) (u) (rc_m)))) = m) ”
  &&  emp
)

noncomputable def transpose_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_contents g n (j + 1) fadj_row_l fadj_col_l rr_m ((@replace_Znth Int) (p) (u) (rc_m)))

noncomputable def transpose_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_inv n m (j + 1) fadj_col_l rr_m ((@replace_Znth Int) (v) ((p + 1)) (pos_m)))

noncomputable def transpose_entail_wit_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((p + 1)) (pos_m)))) = n)

noncomputable def transpose_entail_wit_12_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((p + 1)) (pos_m)))) = n)

noncomputable def transpose_entail_wit_12_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (((@Zlength Int) (((@replace_Znth Int) (p) (u) (rc_m)))) = m)

noncomputable def transpose_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo ((u + 1)) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (csr_lo ((u + 1)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (intArray.full radj_row (n + 1) rr_m_2)
  ** (intArray.full pos n pos_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ (transpose_scatter_contents g n (csr_lo ((u + 1)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m) ” &&
  “ (transpose_scatter_inv n m (csr_lo ((u + 1)) (fadj_row_l)) fadj_col_l rr_m pos_m) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ”
  &&  emp
)

noncomputable def transpose_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_contents g n (csr_lo ((u + 1)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)

noncomputable def transpose_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_scatter_inv n m (csr_lo ((u + 1)) (fadj_row_l)) fadj_col_l rr_m pos_m)

noncomputable def transpose_entail_wit_13_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j >= hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (((@Zlength Int) (rr_m)) = (n + 1))

noncomputable def transpose_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  EX radj_col_l_ : (List Int), EX radj_row_l_ : (List Int), EX pos_l_ : (List Int),
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  TT && emp 
|--
  “ (transpose_spec g fadj_col_l fadj_row_l rc_m rr_m n) ”
  &&  emp
)

noncomputable def transpose_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (transpose_spec g fadj_col_l fadj_row_l rc_m rr_m n)

noncomputable def transpose_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (v : Int) (m : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ (v < n) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < v)) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i radj_row v (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)

noncomputable def transpose_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) ,
forall (PreH1 : (j < m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_l)) = n)) (PreH16 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH17 : (transpose_count_ready n j rr_m)) (PreH18 : (transpose_count_values n j fadj_col_l rr_m)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ (j < m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (transpose_count_ready n j rr_m) ” &&
  “ (transpose_count_values n j fadj_col_l rr_m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j))) ”
  &&  (((fadj_col + (j * sizeof(INT)))) # Int |-> ((Znth j fadj_col_l (0 : Int))))
  ** (intArray.missing_i fadj_col j (0 : Int) (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)

noncomputable def transpose_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (transpose_count_ready n j rr_m) ” &&
  “ (transpose_count_values n j fadj_col_l rr_m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int |-> ((Znth v rr_m (0 : Int))))
  ** (intArray.missing_i radj_row v (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)

noncomputable def transpose_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (pos_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (m : Int) (j : Int) (v : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH14 : (AdjGraphValid g)) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Int) (radj_col_l)) = m)) (PreH17 : (((@Zlength Int) (pos_l)) = n)) (PreH18 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH19 : (transpose_count_ready n j rr_m)) (PreH20 : (transpose_count_values n j fadj_col_l rr_m)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)
|--
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (transpose_count_ready n j rr_m) ” &&
  “ (transpose_count_values n j fadj_col_l rr_m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i radj_row v (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_l)

noncomputable def transpose_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (v < n) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m v sum rr_m cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= m) ” &&
  “ ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int |-> ((Znth v rr_m (0 : Int))))
  ** (intArray.missing_i radj_row v (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)
|--
  “ (v < n) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m v sum rr_m cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= m) ” &&
  “ ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i radj_row v (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v < n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)
|--
  “ (v < n) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m v sum rr_m cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= m) ” &&
  “ ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m))) ”
  &&  (((pos + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos v (0 : Int) n pos_m)
  ** (intArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)

noncomputable def transpose_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rr_m : (List Int)) (pos_m : (List Int)) (cnt_m : (List Int)) (v : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (v >= n)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Int) (radj_col_l)) = m)) (PreH15 : (((@Zlength Int) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m)) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m)) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m)) (PreH19 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH20 : (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m)))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (v >= n) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m v sum rr_m cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (((0 : Int) < v) -> ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= m) ” &&
  “ ((v < n) -> ((sum + ((@Znth Int) (v) (rr_m) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= m))) ”
  &&  (((radj_row + (n * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i radj_row n (0 : Int) (n + 1) rr_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (u < n) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int |-> ((Znth u fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row u (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) ,
forall (PreH1 : (u < n)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : (((@Zlength Int) (rr_m)) = (n + 1))) (PreH14 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m)) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (u < n) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((fadj_row + ((u + 1) * sizeof(INT)))) # Int |-> ((Znth (u + 1) fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row (u + 1) (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (u : Int) (m : Int) (sum : Int) (lo : Int) (hi : Int) (j : Int) ,
forall (PreH1 : (j < hi)) (PreH2 : ((0 : Int) <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Int) (radj_col_l)) = m)) (PreH12 : (((@Zlength Int) (pos_m)) = n)) (PreH13 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Int) (radj_col_l)) = m)) (PreH20 : (((@Zlength Int) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : ((0 : Int) <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ (j < hi) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((fadj_col + (j * sizeof(INT)))) # Int |-> ((Znth j fadj_col_l (0 : Int))))
  ** (intArray.missing_i fadj_col j (0 : Int) (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Int) (radj_col_l)) = m)) (PreH16 : (((@Zlength Int) (pos_m)) = n)) (PreH17 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((pos + (v * sizeof(INT)))) # Int |-> ((Znth v pos_m (0 : Int))))
  ** (intArray.missing_i pos v (0 : Int) n pos_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)

noncomputable def transpose_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < (m_of (fadj_row_l))) ” &&
  “ (p = ((@Znth Int) (v) (pos_m) ((0 : Int)))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((radj_col + (p * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i radj_col p (0 : Int) (m_of (fadj_row_l)) rc_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)

noncomputable def transpose_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (rc_m : (List Int)) (rr_m : (List Int)) (pos_m : (List Int)) (j : Int) (hi : Int) (p : Int) (v : Int) (u : Int) (m : Int) (sum : Int) (lo : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < hi)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Int) (v) (pos_m) ((0 : Int))))) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int))))) (PreH9 : ((0 : Int) <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Int) (radj_col_l)) = m)) (PreH19 : (((@Zlength Int) (pos_m)) = n)) (PreH20 : ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int))) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH22 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH24 : (AdjGraphValid g)) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m)) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m)) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m)) ,
  (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)
  ** (intArray.full pos n pos_m)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < (m_of (fadj_row_l))) ” &&
  “ (p = ((@Znth Int) (v) (pos_m) ((0 : Int)))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m) ”
  &&  (((pos + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos v (0 : Int) n pos_m)
  ** (intArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_row (n + 1) rr_m)

noncomputable def kosaraju_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "radj_row" ) )) # Ptr |->_)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (retval))
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def kosaraju_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "radj_row" ) )) # Ptr |->_)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (retval))
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) (retval_3 : Int) (l_3 : (List Int)) (retval_4 : Int) (l_4 : (List Int)) (retval_5 : Int) (l_5 : (List Int)) (retval_6 : Int) (l_6 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_6)) = n)) (PreH2 : (((@Zlength Int) (l_5)) = n)) (PreH3 : (((@Zlength Int) (l_4)) = n)) (PreH4 : (((@Zlength Int) (l_3)) = n)) (PreH5 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH6 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "timer" ) )) # Int |->_)
  ** (intArray.full retval_6 n l_6)
  ** ((( &( "vis2" ) )) # Ptr |-> (retval_6))
  ** (intArray.full retval_5 n l_5)
  ** ((( &( "fin" ) )) # Ptr |-> (retval_5))
  ** (intArray.full retval_4 n l_4)
  ** ((( &( "vis1" ) )) # Ptr |-> (retval_4))
  ** (intArray.full retval_3 n l_3)
  ** ((( &( "pos" ) )) # Ptr |-> (retval_3))
  ** (intArray.full retval_2 (n + 1) l_2)
  ** ((( &( "radj_row" ) )) # Ptr |-> (retval_2))
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (retval))
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (vis1_l0 : (List Int)) (fin_l0 : (List Int)) (vis2_l0 : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_l0)) = n)) (PreH7 : (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Int) (radj_row_l0)) = (n + 1))) (PreH9 : (((@Zlength Int) (pos_l0)) = n)) (PreH10 : (((@Zlength Int) (vis1_l0)) = n)) (PreH11 : (((@Zlength Int) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "u" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_l0)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_l0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col m radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vm)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vm2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col m radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vm2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full vis2 n ((@replace_Znth Int) (u) ((0 : Int)) (vm2)))
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col m radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def kosaraju_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full vis2 n ((@replace_Znth Int) (u) ((0 : Int)) (vm2)))
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col m radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) (radj_col_l_ : (List Int)) (radj_row_l_ : (List Int)) (pos_l_ : (List Int)) ,
forall (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = (0 : Int))) (PreH6 : (((@Zlength Int) (sid_l)) = n)) (PreH7 : (((@Zlength Int) (vis1_zero)) = n)) (PreH8 : (((@Zlength Int) (vis2_zero)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "u" ) )) # Int |->_)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (vis1_m_ : (List Int)) (fin_m_ : (List Int)) (timer_ : Int) (u : Int) (m : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_zero)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1))) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer_))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m_)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m_)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def kosaraju_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (vis1_m_ : (List Int)) (fin_m_ : (List Int)) (timer_ : Int) (u : Int) (m : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_zero)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1))) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer_))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m_)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m_)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def kosaraju_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (intArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ (((n - 1) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - i)) ”

noncomputable def kosaraju_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kosaraju_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))
  ** (intArray.full fin n fin_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def kosaraju_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))
  ** (intArray.full fin n fin_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH10 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full vis2 n vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kosaraju_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (vis2_m_ : (List Int)) (sid_m_ : (List Int)) (root : Int) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root)) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < n)) (PreH15 : ((0 : Int) <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH18 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH19 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m_)
  ** (intArray.full sid n sid_m_)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def kosaraju_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (vis2_m_ : (List Int)) (sid_m_ : (List Int)) (root : Int) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root)) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < n)) (PreH15 : ((0 : Int) <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH18 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH19 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_m_)
  ** (intArray.full sid n sid_m_)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full vis2 n vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def kosaraju_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full vis2 n vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "timer" ) )) # Int |-> (timer_m))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n order_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kosaraju_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) (retval_3 : Int) (l_3 : (List Int)) (retval_4 : Int) (l_4 : (List Int)) (retval_5 : Int) (l_5 : (List Int)) (retval_6 : Int) (l_6 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_6)) = n)) (PreH2 : (((@Zlength Int) (l_5)) = n)) (PreH3 : (((@Zlength Int) (l_4)) = n)) (PreH4 : (((@Zlength Int) (l_3)) = n)) (PreH5 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH6 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval_6 n l_6)
  ** (intArray.full retval_5 n l_5)
  ** (intArray.full retval_4 n l_4)
  ** (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  EX radj_col_l0 : (List Int), EX radj_row_l0 : (List Int), EX pos_l0 : (List Int), EX vis1_l0 : (List Int), EX fin_l0 : (List Int), EX vis2_l0 : (List Int),
  “ ((Znth n fadj_row_l (0 : Int)) = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_l0)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l0)) = n) ” &&
  “ (((@Zlength Int) (vis1_l0)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full retval (m_of (fadj_row_l)) radj_col_l0)
  ** (intArray.full retval_2 (n + 1) radj_row_l0)
  ** (intArray.full retval_3 n pos_l0)
  ** (intArray.full retval_4 n vis1_l0)
  ** (intArray.full retval_5 n fin_l0)
  ** (intArray.full retval_6 n vis2_l0)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (retval : Int) (l : (List Int)) (l_2 : (List Int)) (l_3 : (List Int)) (l_4 : (List Int)) (l_5 : (List Int)) (l_6 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_6)) = n)) (PreH2 : (((@Zlength Int) (l_5)) = n)) (PreH3 : (((@Zlength Int) (l_4)) = n)) (PreH4 : (((@Zlength Int) (l_3)) = n)) (PreH5 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH6 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH12 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
|--
  EX radj_col_l0 : (List Int),
  “ ((Znth n fadj_row_l (0 : Int)) = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (l_6)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (l_3)) = n) ” &&
  “ (((@Zlength Int) (l_4)) = n) ” &&
  “ (((@Zlength Int) (l_5)) = n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full retval (m_of (fadj_row_l)) radj_col_l0)
)

noncomputable def kosaraju_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (vis1_l0 : (List Int)) (fin_l0 : (List Int)) (vis2_l0 : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_l0)) = n)) (PreH7 : (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Int) (radj_row_l0)) = (n + 1))) (PreH9 : (((@Zlength Int) (pos_l0)) = n)) (PreH10 : (((@Zlength Int) (vis1_l0)) = n)) (PreH11 : (((@Zlength Int) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vis1_l0)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vis2_l0)
|--
  EX vm : (List Int), EX vm2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm)) = n) ” &&
  “ (((@Zlength Int) (vm2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vm)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (vis1_l0 : (List Int)) (fin_l0 : (List Int)) (vis2_l0 : (List Int)) (m : Int) (timer : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_l0)) = n)) (PreH7 : (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Int) (radj_row_l0)) = (n + 1))) (PreH9 : (((@Zlength Int) (pos_l0)) = n)) (PreH10 : (((@Zlength Int) (vis1_l0)) = n)) (PreH11 : (((@Zlength Int) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vis2_l0) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vis1_l0) ((0 : Int))) = (0 : Int))) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (vis1_l0 : (List Int)) (fin_l0 : (List Int)) (vis2_l0 : (List Int)) (m : Int) (timer : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_l0)) = n)) (PreH7 : (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Int) (radj_row_l0)) = (n + 1))) (PreH9 : (((@Zlength Int) (pos_l0)) = n)) (PreH10 : (((@Zlength Int) (vis1_l0)) = n)) (PreH11 : (((@Zlength Int) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vis2_l0) ((0 : Int))) = (0 : Int)))

noncomputable def kosaraju_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (vis1_l0 : (List Int)) (fin_l0 : (List Int)) (vis2_l0 : (List Int)) (m : Int) (timer : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_l0)) = n)) (PreH7 : (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Int) (radj_row_l0)) = (n + 1))) (PreH9 : (((@Zlength Int) (pos_l0)) = n)) (PreH10 : (((@Zlength Int) (vis1_l0)) = n)) (PreH11 : (((@Zlength Int) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vis1_l0) ((0 : Int))) = (0 : Int)))

noncomputable def kosaraju_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full vis2 n ((@replace_Znth Int) (u) ((0 : Int)) (vm2)))
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full fin n fin_l0)
|--
  EX vm_2 : (List Int), EX vm2_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm_2)) = n) ” &&
  “ (((@Zlength Int) (vm2_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (vm_2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (vm2_2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vm_2)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (((@replace_Znth Int) (u) ((0 : Int)) (vm2))) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (((@replace_Znth Int) (u) ((0 : Int)) (vm))) ((0 : Int))) = (0 : Int))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (u) ((0 : Int)) (vm2)))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (u) ((0 : Int)) (vm)))) = n) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (((@replace_Znth Int) (u) ((0 : Int)) (vm2))) ((0 : Int))) = (0 : Int)))

noncomputable def kosaraju_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (((@replace_Znth Int) (u) ((0 : Int)) (vm))) ((0 : Int))) = (0 : Int)))

noncomputable def kosaraju_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (u) ((0 : Int)) (vm2)))) = n)

noncomputable def kosaraju_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (u) ((0 : Int)) (vm)))) = n)

noncomputable def kosaraju_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vm)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2)
|--
  EX vis1_zero : (List Int), EX vis2_zero : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_zero)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vis1_zero)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col m radj_col_l0)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ”
  &&  (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
)

noncomputable def kosaraju_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col m radj_col_l0)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ”

noncomputable def kosaraju_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col m radj_col_l0)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ”

noncomputable def kosaraju_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (radj_col_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col m radj_col_l0)
|--
  (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)

noncomputable def kosaraju_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) (radj_col_l_ : (List Int)) (radj_row_l_ : (List Int)) (pos_l_ : (List Int)) ,
forall (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = (0 : Int))) (PreH6 : (((@Zlength Int) (sid_l)) = n)) (PreH7 : (((@Zlength Int) (vis1_zero)) = n)) (PreH8 : (((@Zlength Int) (vis2_zero)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_)
  ** (intArray.full sid n sid_l)
  ** (intArray.full vis1 n vis1_zero)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vis2_zero)
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX radj_col_l : (List Int), EX radj_row_l : (List Int), EX pos_l : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (0 : Int)) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_col_l_ : (List Int)) (radj_row_l_ : (List Int)) ,
forall (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = (0 : Int))) (PreH6 : (((@Zlength Int) (sid_l)) = n)) (PreH7 : (((@Zlength Int) (vis1_zero)) = n)) (PreH8 : (((@Zlength Int) (vis2_zero)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
|--
  EX radj_col_l : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_zero)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l_ vis1_zero fin_l0 vis1_zero fin_l0 timer n (0 : Int)) ” &&
  “ (dfs1_finish_prefix_marked fin_l0 vis1_zero timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l_ n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full radj_col (m_of (radj_row_l_)) radj_col_l)
)

noncomputable def kosaraju_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (intArray.full vis1 n vis1_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer) ” &&
  “ (timer <= (count_nonzero (vis1_m))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  TT && emp 
|--
  “ (timer <= (count_nonzero (vis1_m))) ” &&
  “ ((0 : Int) <= timer) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (timer <= (count_nonzero (vis1_m)))

noncomputable def kosaraju_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  ((0 : Int) <= timer)

noncomputable def kosaraju_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))

noncomputable def kosaraju_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)

noncomputable def kosaraju_entail_wit_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (csr1_faithful g radj_col_l radj_row_l)

noncomputable def kosaraju_entail_wit_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) = (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)

noncomputable def kosaraju_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (timer : Int) (u : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1)))) ( Unit.unit )) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Int) (sid_l)) = n)) (PreH15 : (((@Zlength Int) (vis2_zero)) = n)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH19 : (csr1_faithful g radj_col_l radj_row_l)) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH24 : ((0 : Int) <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH28 : ((0 : Int) <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH31 : (AdjGraphValid g)) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH33 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_l_)
  ** (intArray.full fin n fin_l_)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis2 n vis2_zero)
|--
  EX vis1_m_ : (List Int), EX fin_m_ : (List Int),
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_v_ n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_v_ n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_v_) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m_)
  ** (intArray.full fin n fin_m_)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (timer : Int) (u : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1)))) ( Unit.unit )) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Int) (sid_l)) = n)) (PreH15 : (((@Zlength Int) (vis2_zero)) = n)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH19 : (csr1_faithful g radj_col_l radj_row_l)) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH24 : ((0 : Int) <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH28 : ((0 : Int) <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH31 : (AdjGraphValid g)) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH33 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  TT && emp 
|--
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_l_ fin_l_ vis1_zero fin_l0 timer_v_ n (u + 1)) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (timer : Int) (u : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1)))) ( Unit.unit )) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Int) (sid_l)) = n)) (PreH15 : (((@Zlength Int) (vis2_zero)) = n)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH19 : (csr1_faithful g radj_col_l radj_row_l)) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH24 : ((0 : Int) <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH28 : ((0 : Int) <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH31 : (AdjGraphValid g)) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH33 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_l_ fin_l_ vis1_zero fin_l0 timer_v_ n (u + 1))

noncomputable def kosaraju_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (timer : Int) (u : Int) (vis1_l_ : (List Int)) (fin_l_ : (List Int)) (timer_v_ : Int) ,
forall (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_)) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u)) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n)) (PreH6 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf Unit ( MonadLib.MonadErr.M  KSt Unit)) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1)))) ( Unit.unit )) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH7 : ((0 : Int) <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_)) (PreH11 : forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Int) (sid_l)) = n)) (PreH15 : (((@Zlength Int) (vis2_zero)) = n)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH19 : (csr1_faithful g radj_col_l radj_row_l)) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH24 : ((0 : Int) <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH28 : ((0 : Int) <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH31 : (AdjGraphValid g)) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH33 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))

noncomputable def kosaraju_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (vis1_m_ : (List Int)) (fin_m_ : (List Int)) (timer_ : Int) (u : Int) (m : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_zero)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1))) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m_)
  ** (intArray.full fin n fin_m_)
  ** (intArray.full vis2 n vis2_zero)
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int), EX pos_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m fin_m vis1_zero fin_l0 timer_ n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_ n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n pos_l_2)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_m_ : (List Int)) (fin_m_ : (List Int)) (timer_ : Int) (u : Int) (m : Int) ,
forall (PreH1 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_zero)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1))) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (vis1_m_)) = n) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (vis1_m_ : (List Int)) (fin_m_ : (List Int)) (timer_ : Int) (u : Int) (m : Int) ,
forall (PreH1 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis2_zero)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : ((0 : Int) <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1))) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH19 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (((@Zlength Int) (vis1_m_)) = n)

noncomputable def kosaraju_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (intArray.full vis1 n vis1_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int), EX pos_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n pos_l_2)
  ** (intArray.full vis1 n vis1_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full vis2 n vis2_zero)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  TT && emp 
|--
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (u + 1)) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : ((Znth u vis1_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : ((0 : Int) <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Int) (sid_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_zero)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH19 : (AdjGraphValid g)) (PreH20 : ((adj_verts (g)) = n)) ,
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (u + 1))

noncomputable def kosaraju_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
|--
  EX fin_m_2 : (List Int), EX order_l : (List Int), EX vis1_m_2 : (List Int), EX vis2_m : (List Int), EX sid_m : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (fin_m_2)) = n) ” &&
  “ (((@Zlength Int) (order_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_m)) = n) ” &&
  “ (((@Zlength Int) (sid_m)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u_2 : Int), ((((0 : Int) <= u_2) ∧ (u_2 < (0 : Int))) -> (((@Znth Int) (u_2) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u_2)) (fin_m_2) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  TT && emp 
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_zero sid_l) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n n) ” &&
  “ forall (u_2 : Int), ((((0 : Int) <= u_2) ∧ (u_2 < (0 : Int))) -> (((@Znth Int) (u_2) (pos_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u_2)) (fin_m) ((0 : Int))))) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (fin_m)) = n) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (csr_wf2 g fadj_col_l fadj_row_l vis2_zero sid_l)

noncomputable def kosaraju_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n n)

noncomputable def kosaraju_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  forall (u_2 : Int), ((((0 : Int) <= u_2) ∧ (u_2 < (0 : Int))) -> (((@Znth Int) (u_2) (pos_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u_2)) (fin_m) ((0 : Int)))))

noncomputable def kosaraju_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (((@Zlength Int) (pos_l)) = n)

noncomputable def kosaraju_entail_wit_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (u : Int) (timer : Int) ,
forall (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (((@Zlength Int) (fin_m)) = n)

noncomputable def kosaraju_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full pos n ((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))
  ** (intArray.full fin n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (fin_m_2)) = n) ” &&
  “ (((@Zlength Int) (order_l_2)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_m_2)) = n) ” &&
  “ (((@Zlength Int) (sid_m_2)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < (i + 1))) -> (((@Znth Int) (u) (order_l_2) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m_2) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer_m n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m_2)
  ** (intArray.full vis2 n vis2_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l_2)
  ** (intArray.full vis1 n vis1_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  TT && emp 
|--
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < (i + 1))) -> (((@Znth Int) (u) (((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l))) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))) = n) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  forall (u : Int), ((((0 : Int) <= u) ∧ (u < (i + 1))) -> (((@Znth Int) (u) (((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l))) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))

noncomputable def kosaraju_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))) = n)

noncomputable def kosaraju_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((0 : Int) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m_2)
  ** (intArray.full vis2 n vis2_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l_2)
  ** (intArray.full vis1 n vis1_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  TT && emp 
|--
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (0 : Int)) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (0 : Int))

noncomputable def kosaraju_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  (intArray.full pos n order_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (Znth k order_l (0 : Int))) ” &&
  “ ((Znth k order_l (0 : Int)) < n) ” &&
  “ ((Znth k order_l (0 : Int)) = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  TT && emp 
|--
  “ ((Znth k order_l (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth k order_l (0 : Int))) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  ((Znth k order_l (0 : Int)) < n)

noncomputable def kosaraju_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  ((0 : Int) <= (Znth k order_l (0 : Int)))

noncomputable def kosaraju_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full sid n ((@replace_Znth Int) (root) (root) (sid_m)))
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX sid_m1 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root) ” &&
  “ (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full sid n sid_m1)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  TT && emp 
|--
  “ (((@Znth Int) (root) (((@replace_Znth Int) (root) (root) (sid_m))) ((0 : Int))) = root) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m ((@replace_Znth Int) (root) (root) (sid_m))) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (((@Znth Int) (root) (((@replace_Znth Int) (root) (root) (sid_m))) ((0 : Int))) = root)

noncomputable def kosaraju_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (csr_wf2 g fadj_col_l fadj_row_l vis2_m ((@replace_Znth Int) (root) (root) (sid_m)))

noncomputable def kosaraju_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (vis2_l_ : (List Int)) (sid_l_ : (List Int)) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_l_ sid_l_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_l_ sid_l_ root)) (PreH3 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_l_ sid_l_ timer_m n (k + 1))) (PreH4 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_)) (PreH5 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH6 : (AdjGraphValid g)) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH9 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH10 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (m = (m_of (fadj_row_l)))) (PreH17 : (m = (m_of (radj_row_l)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 2147483646)) (PreH20 : ((0 : Int) <= k)) (PreH21 : (k < n)) (PreH22 : ((0 : Int) <= root)) (PreH23 : (root < n)) (PreH24 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH25 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH26 : (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root)) (PreH27 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH28 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l_)
  ** (intArray.full sid n sid_l_)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX vis2_m_ : (List Int), EX sid_m_ : (List Int),
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n) ” &&
  “ (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_m_)
  ** (intArray.full sid n sid_m_)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_entail_wit_15_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (vis2_m_ : (List Int)) (sid_m_ : (List Int)) (root : Int) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root)) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < n)) (PreH15 : ((0 : Int) <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH18 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH19 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_m_)
  ** (intArray.full sid n sid_m_)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m_2)
  ** (intArray.full vis2 n vis2_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l_2)
  ** (intArray.full vis1 n vis1_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (vis2_m_ : (List Int)) (sid_m_ : (List Int)) (root : Int) (m : Int) (k : Int) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root)) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < n)) (PreH15 : ((0 : Int) <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH18 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH19 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1))) ,
  TT && emp 
|--
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_) ((0 : Int))) = ((@Znth Int) (v) (sid_m_) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_) ((0 : Int))) = ((@Znth Int) (v) (sid_m_) ((0 : Int))))))))) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_15_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (vis2_m_ : (List Int)) (sid_m_ : (List Int)) (root : Int) (m : Int) (k : Int) ,
forall (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n)) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root)) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < n)) (PreH15 : ((0 : Int) <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH18 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH19 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1))) ,
  (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_) ((0 : Int))) = ((@Znth Int) (v) (sid_m_) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_) ((0 : Int))) = ((@Znth Int) (v) (sid_m_) ((0 : Int)))))))))

noncomputable def kosaraju_entail_wit_15_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full vis2 n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m_2)
  ** (intArray.full vis2 n vis2_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l_2)
  ** (intArray.full vis1 n vis1_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  TT && emp 
|--
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (k + 1)) ”
  &&  emp
)

noncomputable def kosaraju_entail_wit_15_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))

noncomputable def kosaraju_entail_wit_15_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) ≠ (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (k + 1))

noncomputable def kosaraju_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  EX sid_m_2 : (List Int), EX vis2_m_2 : (List Int), EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m_2)
  ** (intArray.full radj_col m radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n order_l_2)
  ** (intArray.full vis1 n vis1_m_2)
  ** (intArray.full fin n fin_m_2)
  ** (intArray.full vis2 n vis2_m_2)
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (radj_col : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
|--
  EX radj_col_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full radj_col m radj_col_l_2)
)

noncomputable def kosaraju_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (radj_row_l : (List Int)) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
|--
  EX sid_l_ : (List Int),
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_l_) ((0 : Int))) = ((@Znth Int) (v) (sid_l_) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_l_) ((0 : Int))) = ((@Znth Int) (v) (sid_l_) ((0 : Int)))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l_)

noncomputable def kosaraju_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : (AdjGraphValid g)) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH6 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (((fadj_row + (n * sizeof(INT)))) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** (intArray.missing_i fadj_row n (0 : Int) (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : (AdjGraphValid g)) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH6 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "radj_col" ) )) # Ptr |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((Znth n fadj_row_l (0 : Int)) > (0 : Int)) ”
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : ((Znth n fadj_row_l (0 : Int)) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((Znth n fadj_row_l (0 : Int)) >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH8 : (AdjGraphValid g)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "radj_col" ) )) # Ptr |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((Znth n fadj_row_l (0 : Int)) > (0 : Int)) ”
)

noncomputable def kosaraju_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : ((Znth n fadj_row_l (0 : Int)) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((Znth n fadj_row_l (0 : Int)) >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH8 : (AdjGraphValid g)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  ((( &( "radj_col" ) )) # Ptr |->_)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((Znth n fadj_row_l (0 : Int)) > (0 : Int)) ”

noncomputable def kosaraju_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH4 : (AdjGraphValid g)) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH6 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((Znth n fadj_row_l (0 : Int)) > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  kosaraju_partial_solve_wit_2_pure (programVariables := programVariables) -> kosaraju_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def kosaraju_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH5 : (AdjGraphValid g)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH7 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ ((n + 1) > (0 : Int)) ” &&
  “ (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH2 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH6 : (AdjGraphValid g)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH8 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ (n > (0 : Int)) ” &&
  “ (((@Zlength Int) (l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) (retval_3 : Int) (l_3 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_3)) = n)) (PreH2 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH3 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH7 : (AdjGraphValid g)) (PreH8 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH9 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ (n > (0 : Int)) ” &&
  “ (((@Zlength Int) (l_3)) = n) ” &&
  “ (((@Zlength Int) (l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) (retval_3 : Int) (l_3 : (List Int)) (retval_4 : Int) (l_4 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_4)) = n)) (PreH2 : (((@Zlength Int) (l_3)) = n)) (PreH3 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH4 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH8 : (AdjGraphValid g)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH10 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval_4 n l_4)
  ** (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ (n > (0 : Int)) ” &&
  “ (((@Zlength Int) (l_4)) = n) ” &&
  “ (((@Zlength Int) (l_3)) = n) ” &&
  “ (((@Zlength Int) (l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full retval_4 n l_4)
  ** (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (retval : Int) (l : (List Int)) (retval_2 : Int) (l_2 : (List Int)) (retval_3 : Int) (l_3 : (List Int)) (retval_4 : Int) (l_4 : (List Int)) (retval_5 : Int) (l_5 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l_5)) = n)) (PreH2 : (((@Zlength Int) (l_4)) = n)) (PreH3 : (((@Zlength Int) (l_3)) = n)) (PreH4 : (((@Zlength Int) (l_2)) = (n + 1))) (PreH5 : (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH9 : (AdjGraphValid g)) (PreH10 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH11 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : ((m_of (fadj_row_l)) > (0 : Int))) ,
  (intArray.full retval_5 n l_5)
  ** (intArray.full retval_4 n l_4)
  ** (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)
|--
  “ (n > (0 : Int)) ” &&
  “ (((@Zlength Int) (l_5)) = n) ” &&
  “ (((@Zlength Int) (l_4)) = n) ” &&
  “ (((@Zlength Int) (l_3)) = n) ” &&
  “ (((@Zlength Int) (l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (l)) = (Znth n fadj_row_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full retval_5 n l_5)
  ** (intArray.full retval_4 n l_4)
  ** (intArray.full retval_3 n l_3)
  ** (intArray.full retval_2 (n + 1) l_2)
  ** (intArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full sid n sid_l)

noncomputable def kosaraju_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vm)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2)
|--
  “ (u < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm)) = n) ” &&
  “ (((@Zlength Int) (vm2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vis1 u (0 : Int) n vm)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2)

noncomputable def kosaraju_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vm : (List Int)) (vm2 : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = (0 : Int))) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (fin_l0)) = n)) (PreH10 : (((@Zlength Int) (vm)) = n)) (PreH11 : (((@Zlength Int) (vm2)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int)))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH15 : (AdjGraphValid g)) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH18 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vm2)
|--
  “ (u < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm)) = n) ” &&
  “ (((@Zlength Int) (vm2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < u)) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vis2 u (0 : Int) n vm2)
  ** (intArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col m radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full fin n fin_l0)

noncomputable def kosaraju_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (timer = (0 : Int))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis1_zero)) = n)) (PreH7 : (((@Zlength Int) (vis2_zero)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : (AdjGraphValid g)) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH14 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (((@Zlength Int) (pos_l0)) = n) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = m) ” &&
  “ (m <= 2147483646) ” &&
  “ ((0 : Int) <= m) ”
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2147483646) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = m) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l0)) = n) ”
)

noncomputable def kosaraju_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ ((0 : Int) <= m) ”

noncomputable def kosaraju_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (m <= 2147483646) ”

noncomputable def kosaraju_partial_solve_wit_10_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (((@Zlength Int) (radj_col_l0)) = m) ”

noncomputable def kosaraju_partial_solve_wit_10_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ”

noncomputable def kosaraju_partial_solve_wit_10_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = (0 : Int))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis1_zero)) = n)) (PreH13 : (((@Zlength Int) (vis2_zero)) = n)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (((@Zlength Int) (pos_l0)) = n) ”

noncomputable def kosaraju_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (radj_col_l0 : (List Int)) (radj_row_l0 : (List Int)) (pos_l0 : (List Int)) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (m : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (timer = (0 : Int))) (PreH5 : (((@Zlength Int) (sid_l)) = n)) (PreH6 : (((@Zlength Int) (vis1_zero)) = n)) (PreH7 : (((@Zlength Int) (vis2_zero)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH11 : (AdjGraphValid g)) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH14 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full vis1 n vis1_zero)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = m) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l0)) = n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_zero)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (intArray.full radj_row (n + 1) radj_row_l0)
  ** (intArray.full pos n pos_l0)
  ** (intArray.full sid n sid_l)
  ** (intArray.full vis1 n vis1_zero)
  ** (intArray.full fin n fin_l0)
  ** (intArray.full vis2 n vis2_zero)

noncomputable def kosaraju_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  kosaraju_partial_solve_wit_10_pure (programVariables := programVariables) -> kosaraju_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def kosaraju_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (u : Int) (timer : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Int) (sid_l)) = n)) (PreH9 : (((@Zlength Int) (vis1_m)) = n)) (PreH10 : (((@Zlength Int) (vis2_zero)) = n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH17 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH18 : (AdjGraphValid g)) (PreH19 : ((adj_verts (g)) = n)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (u < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int |-> ((Znth u vis1_m (0 : Int))))
  ** (intArray.missing_i vis1 u (0 : Int) n vis1_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)

noncomputable def kosaraju_partial_solve_wit_12_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (timer : Int) (u : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (((@Zlength Int) (sid_l)) = n)) (PreH4 : (((@Zlength Int) (vis2_zero)) = n)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH6 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH7 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH8 : (csr1_faithful g radj_col_l radj_row_l)) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH11 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH12 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH13 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH14 : ((0 : Int) <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH18 : ((0 : Int) <= timer)) (PreH19 : (timer <= (count_nonzero (vis1_m)))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH23 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (timer < n) ”
) ∨
(
forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (timer : Int) (u : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (timer <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (u >= INT_MIN)) (PreH6 : (timer >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis2_zero)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH16 : (csr1_faithful g radj_col_l radj_row_l)) (PreH17 : ((adj_verts (g)) = n)) (PreH18 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH19 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH21 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH22 : ((0 : Int) <= u)) (PreH23 : (u < n)) (PreH24 : (n <= 2147483646)) (PreH25 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH26 : ((0 : Int) <= timer)) (PreH27 : (timer <= (count_nonzero (vis1_m)))) (PreH28 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH29 : (AdjGraphValid g)) (PreH30 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH31 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (timer < n) ”
)

noncomputable def kosaraju_partial_solve_wit_12_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (timer : Int) (u : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (u <= INT_MAX)) (PreH2 : (timer <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (u >= INT_MIN)) (PreH6 : (timer >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (((@Zlength Int) (sid_l)) = n)) (PreH12 : (((@Zlength Int) (vis2_zero)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH15 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH16 : (csr1_faithful g radj_col_l radj_row_l)) (PreH17 : ((adj_verts (g)) = n)) (PreH18 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH19 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH21 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH22 : ((0 : Int) <= u)) (PreH23 : (u < n)) (PreH24 : (n <= 2147483646)) (PreH25 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH26 : ((0 : Int) <= timer)) (PreH27 : (timer <= (count_nonzero (vis1_m)))) (PreH28 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH29 : (AdjGraphValid g)) (PreH30 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH31 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (intArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (intArray.full vis1 n vis1_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (intArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (timer < n) ”

noncomputable def kosaraju_partial_solve_wit_12_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (sid_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (vis2_zero : (List Int)) (vis1_m : (List Int)) (fin_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (m : Int) (timer : Int) (u : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (((@Zlength Int) (sid_l)) = n)) (PreH4 : (((@Zlength Int) (vis2_zero)) = n)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int)))) (PreH6 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n)) (PreH7 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m)) (PreH8 : (csr1_faithful g radj_col_l radj_row_l)) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer)) (PreH11 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u)) (PreH12 : (dfs1_finish_prefix_marked fin_m vis1_m timer n)) (PreH13 : ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n)))))) (PreH14 : ((0 : Int) <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int))) (PreH18 : ((0 : Int) <= timer)) (PreH19 : (timer <= (count_nonzero (vis1_m)))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH21 : (AdjGraphValid g)) (PreH22 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH23 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_zero)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer) ” &&
  “ (timer <= (count_nonzero (vis1_m))) ” &&
  “ (timer < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer) ” &&
  “ (timer <= (count_nonzero (vis1_m))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)
  ** (intArray.full pos n pos_l)
  ** (intArray.full vis2 n vis2_zero)

noncomputable def kosaraju_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  kosaraju_partial_solve_wit_12_pure (programVariables := programVariables) -> kosaraju_partial_solve_wit_12_aux (programVariables := programVariables)

noncomputable def kosaraju_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (i < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (fin_m)) = n) ” &&
  “ (((@Zlength Int) (order_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_m)) = n) ” &&
  “ (((@Zlength Int) (sid_m)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (((fin + (((n - 1) - i) * sizeof(INT)))) # Int |-> ((Znth ((n - 1) - i) fin_m (0 : Int))))
  ** (intArray.missing_i fin ((n - 1) - i) (0 : Int) n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_l0 : (List Int)) (vis1_zero : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (i : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (fin_m)) = n)) (PreH9 : (((@Zlength Int) (order_l)) = n)) (PreH10 : (((@Zlength Int) (vis1_m)) = n)) (PreH11 : (((@Zlength Int) (vis2_m)) = n)) (PreH12 : (((@Zlength Int) (sid_m)) = n)) (PreH13 : forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int)))) (PreH14 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int)))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH17 : (AdjGraphValid g)) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH20 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full fin n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (i < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (fin_m)) = n) ” &&
  “ (((@Zlength Int) (order_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_m)) = n) ” &&
  “ (((@Zlength Int) (sid_m)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < i)) -> (((@Znth Int) (u) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (((pos + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i pos i (0 : Int) n order_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH10 : (AdjGraphValid g)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH13 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) (PreH15 : ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (k < n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ ((k = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ”
  &&  (((pos + (k * sizeof(INT)))) # Int |-> ((Znth k order_l (0 : Int))))
  ** (intArray.missing_i pos k (0 : Int) n order_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root < n)) (PreH9 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH10 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH12 : (AdjGraphValid g)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH15 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (((vis2 + (root * sizeof(INT)))) # Int |-> ((Znth root vis2_m (0 : Int))))
  ** (intArray.missing_i vis2 root (0 : Int) n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : ((Znth root vis2_m (0 : Int)) = (0 : Int))) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH13 : (AdjGraphValid g)) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH16 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m)) ,
  (intArray.full vis2 n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ ((Znth root vis2_m (0 : Int)) = (0 : Int)) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (((sid + (root * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i sid root (0 : Int) n sid_m)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (vis2_m : (List Int)) (sid_m : (List Int)) (timer_m : Int) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (sid_m1 : (List Int)) (m : Int) (k : Int) (root : Int) (vis2 : Int) (fin : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) ,
forall (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1)) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l)) (PreH3 : (AdjGraphValid g)) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l)) (PreH6 : ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int))) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m = (m_of (radj_row_l)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 2147483646)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root < n)) (PreH15 : (root = ((@Znth Int) (k) (order_l) ((0 : Int))))) (PreH16 : (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int))) (PreH17 : (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root)) (PreH18 : (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m)))) (PreH19 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k)) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full sid n sid_m1)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1) ” &&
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
  “ (root = root) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root) ” &&
  “ (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root) ” &&
  “ (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_m)
  ** (intArray.full sid n sid_m1)
  ** (intArray.full fin n fin_m)
  ** (intArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)

noncomputable def kosaraju_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (m : Int) (radj_col : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full radj_col m radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full radj_col m radj_col_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)

noncomputable def kosaraju_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (radj_row_l : (List Int)) (m : Int) (radj_row : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)

noncomputable def kosaraju_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (fin_m : (List Int)) (order_l : (List Int)) (vis1_m : (List Int)) (radj_row_l : (List Int)) (m : Int) (pos : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full pos n order_l)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full pos n order_l)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)

noncomputable def kosaraju_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (fin_m : (List Int)) (vis1_m : (List Int)) (radj_row_l : (List Int)) (m : Int) (vis1 : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis1 n vis1_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full vis1 n vis1_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)

noncomputable def kosaraju_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (fin_m : (List Int)) (radj_row_l : (List Int)) (m : Int) (fin : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full fin n fin_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full fin n fin_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)

noncomputable def kosaraju_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (n : Int) (fadj_col : Int) (fadj_row : Int) (sid : Int) (sid_m : (List Int)) (vis2_m : (List Int)) (radj_row_l : (List Int)) (m : Int) (vis2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int))))))))) ,
  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)
  ** (intArray.full vis2 n vis2_m)
|--
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m) ((0 : Int))) = ((@Znth Int) (v) (sid_m) ((0 : Int)))))))) ”
  &&  (intArray.full vis2 n vis2_m)
  ** (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_m)

noncomputable def transpose_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : AdjGraph) (fadj_col_l : (List Int)) (fadj_row_l : (List Int)) (radj_col_l : (List Int)) (radj_row_l : (List Int)) (pos_l : (List Int)) (n : Int) (m : Int) (fadj_col : Int) (fadj_row : Int) (radj_col : Int) (radj_row : Int) (pos : Int) ,
  (“ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (radj_row_l)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (intArray.full radj_row (n + 1) radj_row_l)
  ** (intArray.full pos n pos_l))
|--
  EX g_2 : AdjGraph,
  EX fadj_col_l_2 : (List Int),
  EX fadj_row_l_2 : (List Int),
  EX radj_col_l_2 : (List Int),
  EX radj_row_l_2 : (List Int),
  EX pos_l_2 : (List Int),
  (“ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l_2))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l_2)) = (0 : Int)) ” &&
  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2) ” &&
  “ (AdjGraphValid g_2) ” &&
  “ ((adj_verts (g_2)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l_2)) = m) ” &&
  “ (((@Zlength Int) (radj_row_l_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l_2)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full radj_col (m_of (fadj_row_l_2)) radj_col_l_2)
  ** (intArray.full radj_row (n + 1) radj_row_l_2)
  ** (intArray.full pos n pos_l_2))
  **
  (  (EX radj_col_l__2 : (List Int), EX radj_row_l__2 : (List Int), EX pos_l__2 : (List Int),
  “ (transpose_spec g_2 fadj_col_l_2 fadj_row_l_2 radj_col_l__2 radj_row_l__2 n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2)
  ** (intArray.full fadj_row (n + 1) fadj_row_l_2)
  ** (intArray.full radj_col (m_of (fadj_row_l_2)) radj_col_l__2)
  ** (intArray.full radj_row (n + 1) radj_row_l__2)
  ** (intArray.full pos n pos_l__2))
  -*
  (EX radj_col_l_ : (List Int), EX radj_row_l_ : (List Int), EX pos_l_ : (List Int),
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_)))

noncomputable def dfs2_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_bind_spec (programVariables := programVariables)

noncomputable def dfs2_low_level_spec_entail_phase2_spec [programVariables : CEnv] : Prop :=
SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_phase2_spec (programVariables := programVariables)

noncomputable def dfs2_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_high_level_spec (programVariables := programVariables)

noncomputable def dfs1_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_bind_spec (programVariables := programVariables)

noncomputable def dfs1_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_high_level_spec (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_transpose_safety_wit_1 : transpose_safety_wit_1 (programVariables := programVariables)
  proof_of_transpose_safety_wit_2 : transpose_safety_wit_2 (programVariables := programVariables)
  proof_of_transpose_safety_wit_3 : transpose_safety_wit_3 (programVariables := programVariables)
  proof_of_transpose_safety_wit_4 : transpose_safety_wit_4 (programVariables := programVariables)
  proof_of_transpose_safety_wit_5 : transpose_safety_wit_5 (programVariables := programVariables)
  proof_of_transpose_safety_wit_7 : transpose_safety_wit_7 (programVariables := programVariables)
  proof_of_transpose_safety_wit_8 : transpose_safety_wit_8 (programVariables := programVariables)
  proof_of_transpose_safety_wit_9 : transpose_safety_wit_9 (programVariables := programVariables)
  proof_of_transpose_safety_wit_10 : transpose_safety_wit_10 (programVariables := programVariables)
  proof_of_transpose_safety_wit_11 : transpose_safety_wit_11 (programVariables := programVariables)
  proof_of_transpose_safety_wit_12 : transpose_safety_wit_12 (programVariables := programVariables)
  proof_of_transpose_safety_wit_13 : transpose_safety_wit_13 (programVariables := programVariables)
  proof_of_transpose_safety_wit_14 : transpose_safety_wit_14 (programVariables := programVariables)
  proof_of_transpose_safety_wit_15 : transpose_safety_wit_15 (programVariables := programVariables)
  proof_of_transpose_safety_wit_16 : transpose_safety_wit_16 (programVariables := programVariables)
  proof_of_transpose_safety_wit_17 : transpose_safety_wit_17 (programVariables := programVariables)
  proof_of_transpose_safety_wit_18 : transpose_safety_wit_18 (programVariables := programVariables)
  proof_of_transpose_safety_wit_19 : transpose_safety_wit_19 (programVariables := programVariables)
  proof_of_transpose_safety_wit_20 : transpose_safety_wit_20 (programVariables := programVariables)
  proof_of_transpose_safety_wit_21 : transpose_safety_wit_21 (programVariables := programVariables)
  proof_of_transpose_safety_wit_22 : transpose_safety_wit_22 (programVariables := programVariables)
  proof_of_transpose_safety_wit_23 : transpose_safety_wit_23 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_1 : transpose_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_2 : transpose_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_3 : transpose_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_4 : transpose_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_5 : transpose_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_6 : transpose_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_7 : transpose_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_8 : transpose_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_9 : transpose_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_10 : transpose_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_11 : transpose_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_12 : transpose_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_13 : transpose_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_transpose_partial_solve_wit_14 : transpose_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_1 : kosaraju_safety_wit_1 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_2 : kosaraju_safety_wit_2 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_3 : kosaraju_safety_wit_3 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_4 : kosaraju_safety_wit_4 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_5 : kosaraju_safety_wit_5 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_6 : kosaraju_safety_wit_6 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_7 : kosaraju_safety_wit_7 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_8 : kosaraju_safety_wit_8 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_9 : kosaraju_safety_wit_9 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_10 : kosaraju_safety_wit_10 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_11 : kosaraju_safety_wit_11 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_12 : kosaraju_safety_wit_12 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_13 : kosaraju_safety_wit_13 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_14 : kosaraju_safety_wit_14 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_15 : kosaraju_safety_wit_15 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_16 : kosaraju_safety_wit_16 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_17 : kosaraju_safety_wit_17 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_18 : kosaraju_safety_wit_18 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_19 : kosaraju_safety_wit_19 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_20 : kosaraju_safety_wit_20 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_21 : kosaraju_safety_wit_21 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_22 : kosaraju_safety_wit_22 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_23 : kosaraju_safety_wit_23 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_24 : kosaraju_safety_wit_24 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_25 : kosaraju_safety_wit_25 (programVariables := programVariables)
  proof_of_kosaraju_safety_wit_26 : kosaraju_safety_wit_26 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_14 : kosaraju_entail_wit_14 (programVariables := programVariables)
  proof_of_kosaraju_return_wit_1 : kosaraju_return_wit_1 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_1 : kosaraju_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_2 : kosaraju_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_3 : kosaraju_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_4 : kosaraju_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_5 : kosaraju_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_6 : kosaraju_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_7 : kosaraju_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_8 : kosaraju_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_9 : kosaraju_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_10 : kosaraju_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_11 : kosaraju_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_12 : kosaraju_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_13 : kosaraju_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_14 : kosaraju_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_15 : kosaraju_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_16 : kosaraju_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_17 : kosaraju_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_18 : kosaraju_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_19 : kosaraju_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_20 : kosaraju_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_21 : kosaraju_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_22 : kosaraju_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_23 : kosaraju_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_24 : kosaraju_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_transpose_safety_wit_6 : transpose_safety_wit_6 (programVariables := programVariables)
  proof_of_transpose_entail_wit_1 : transpose_entail_wit_1 (programVariables := programVariables)
  proof_of_transpose_entail_wit_2 : transpose_entail_wit_2 (programVariables := programVariables)
  proof_of_transpose_entail_wit_3 : transpose_entail_wit_3 (programVariables := programVariables)
  proof_of_transpose_entail_wit_4 : transpose_entail_wit_4 (programVariables := programVariables)
  proof_of_transpose_entail_wit_5 : transpose_entail_wit_5 (programVariables := programVariables)
  proof_of_transpose_entail_wit_6 : transpose_entail_wit_6 (programVariables := programVariables)
  proof_of_transpose_entail_wit_7 : transpose_entail_wit_7 (programVariables := programVariables)
  proof_of_transpose_entail_wit_8 : transpose_entail_wit_8 (programVariables := programVariables)
  proof_of_transpose_entail_wit_9 : transpose_entail_wit_9 (programVariables := programVariables)
  proof_of_transpose_entail_wit_10 : transpose_entail_wit_10 (programVariables := programVariables)
  proof_of_transpose_entail_wit_11 : transpose_entail_wit_11 (programVariables := programVariables)
  proof_of_transpose_entail_wit_12 : transpose_entail_wit_12 (programVariables := programVariables)
  proof_of_transpose_entail_wit_13 : transpose_entail_wit_13 (programVariables := programVariables)
  proof_of_transpose_return_wit_1 : transpose_return_wit_1 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_1 : kosaraju_entail_wit_1 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_2 : kosaraju_entail_wit_2 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_3 : kosaraju_entail_wit_3 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_4 : kosaraju_entail_wit_4 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_5 : kosaraju_entail_wit_5 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_6 : kosaraju_entail_wit_6 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_7 : kosaraju_entail_wit_7 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_8_1 : kosaraju_entail_wit_8_1 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_8_2 : kosaraju_entail_wit_8_2 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_9 : kosaraju_entail_wit_9 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_10 : kosaraju_entail_wit_10 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_11 : kosaraju_entail_wit_11 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_12 : kosaraju_entail_wit_12 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_13 : kosaraju_entail_wit_13 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_15_1 : kosaraju_entail_wit_15_1 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_15_2 : kosaraju_entail_wit_15_2 (programVariables := programVariables)
  proof_of_kosaraju_entail_wit_16 : kosaraju_entail_wit_16 (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_2_pure : kosaraju_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_10_pure : kosaraju_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_kosaraju_partial_solve_wit_12_pure : kosaraju_partial_solve_wit_12_pure (programVariables := programVariables)
  proof_of_transpose_low_level_spec_entail_high_level_spec : transpose_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec (programVariables := programVariables)
  proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal
