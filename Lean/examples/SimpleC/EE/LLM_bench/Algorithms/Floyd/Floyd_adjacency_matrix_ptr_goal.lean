import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program
import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.Floyd.storage_model
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program
open FloydGraph FloydAdjacencyMatrix2Darray SimpleC.EE.QCP_demos_LLM
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance Floyd_adjacency_matrix_ptr_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 10)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < 10)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH17 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH18 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH19 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH20 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik < 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
)

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((dik + dkj) <= INT_MAX) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((INT_MIN) <= (dik + dkj)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
)

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((dik + dkj) <= INT_MAX) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((INT_MIN) <= (dik + dkj)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < 10)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < 10)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH22 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH24 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH25 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < 10)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < 10)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH22 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH24 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH25 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def floyd_adjacency_matrix_ptr_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
) ∨
(
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
|--
  EX dist_i : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
|--
  EX dist_j : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_ptr dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth k dist_j_2 __default)))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k retval dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ (j < ((@Zlength Int) ((Znth k dist_j __default)))) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (j < ((@Zlength Int) ((Znth k dist_j __default))))

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((@Zlength Int) ((Znth k dist_j __default))) = 10)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((@Zlength Int) ((Znth i dist_j __default))) = 10)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < ((@Zlength Int) ((Znth k dist_j __default))))) (PreH21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (intArray.full row_k_ptr ((@Zlength Int) ((Znth k dist_j __default))) (Znth k dist_j __default))
  ** (intPtrArray2.missing_i dist 10 k row_k_ptr dist_j)
  ** (((dist + (k * sizeof(PTR)))) # Ptr |-> (row_k_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < ((@Zlength Int) ((Znth k dist_j __default))))) (PreH21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (intArray.full row_k_ptr ((@Zlength Int) ((Znth k dist_j __default))) (Znth k dist_j __default))
  ** (intPtrArray2.missing_i dist 10 k row_k_ptr dist_j)
  ** (((dist + (k * sizeof(PTR)))) # Ptr |-> (row_k_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : ((0 : Int) <= k)) (PreH21 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH26 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH27 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH28 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) = (Znth j (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH25 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) = (Znth j (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < 10)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < 10)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH22 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH24 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH25 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) <= INT_MAX)) (PreH2 : ((dik + dkj) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : ((dik + dkj) < dij)) (PreH6 : (dkj < 1000000000)) (PreH7 : (dik < 1000000000)) (PreH8 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 10)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < n)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < 10)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j < 10)) (PreH23 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH24 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH25 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH26 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH27 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH28 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH29 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH31 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_8_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_i : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
  ** ((( &( "i" ) )) # Int |->_)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X)

noncomputable def floyd_adjacency_matrix_ptr_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
|--
  EX dist1 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def floyd_adjacency_matrix_ptr_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X)

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ (j < n) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 10)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < 10)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH17 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < ((@Zlength Int) ((Znth k dist_j __default))))) (PreH20 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH22 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_k_ptr dist_j)
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth k dist_j __default)))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (((row_k_ptr + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 k row_k_ptr dist_j)
  ** (intArray.missing_i row_k_ptr j (0 : Int) ((@Zlength Int) ((Znth k dist_j __default))) (Znth k dist_j __default))
  ** (((dist + (k * sizeof(PTR)))) # Ptr |-> (row_k_ptr))

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 10)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < 10)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH17 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH18 : ((0 : Int) <= k)) (PreH19 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH23 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j) ” &&
  “ (retval = row_ptr) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 10)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < 10)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH17 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j) ” &&
  “ (retval = row_ptr) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) < dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((dik + dkj) < dij) ” &&
  “ (dkj < 1000000000) ” &&
  “ (dik < 1000000000) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j __default) (0 : Int))) ” &&
  “ (dij = (Znth j (Znth i dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)

noncomputable def floyd_adjacency_matrix_ptr_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j) ” &&
  “ (retval = row_ptr) ” &&
  “ ((dik + dkj) < dij) ” &&
  “ (dkj < 1000000000) ” &&
  “ (dik < 1000000000) ” &&
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j __default) (0 : Int))) ” &&
  “ (dij = (Znth j (Znth i dist_j __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (((retval + (j * sizeof(INT)))) # Int |->_)
  ** (intPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (dist0 : (List (List Int))) (n : Int) (dist : Int) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0))
|--
  EX g_2 : G,
  EX dist0_2 : (List (List Int)),
  EX X : (Unit -> (state -> Prop)),
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g_2 n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0_2)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g_2) (n)) X) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g_2)) dist dist0_2))
  **
  (  (EX dist1_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1_2))
  -*
  (EX dist1 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_1 : floyd_adjacency_matrix_ptr_safety_wit_1 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_2 : floyd_adjacency_matrix_ptr_safety_wit_2 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_3 : floyd_adjacency_matrix_ptr_safety_wit_3 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_4 : floyd_adjacency_matrix_ptr_safety_wit_4 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_5 : floyd_adjacency_matrix_ptr_safety_wit_5 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_8 : floyd_adjacency_matrix_ptr_safety_wit_8 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_9 : floyd_adjacency_matrix_ptr_safety_wit_9 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_10 : floyd_adjacency_matrix_ptr_safety_wit_10 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_11 : floyd_adjacency_matrix_ptr_safety_wit_11 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_12 : floyd_adjacency_matrix_ptr_safety_wit_12 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_13 : floyd_adjacency_matrix_ptr_safety_wit_13 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_14 : floyd_adjacency_matrix_ptr_safety_wit_14 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_15 : floyd_adjacency_matrix_ptr_safety_wit_15 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_16 : floyd_adjacency_matrix_ptr_safety_wit_16 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_17 : floyd_adjacency_matrix_ptr_safety_wit_17 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_18 : floyd_adjacency_matrix_ptr_safety_wit_18 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_19 : floyd_adjacency_matrix_ptr_safety_wit_19 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_1 : floyd_adjacency_matrix_ptr_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_2 : floyd_adjacency_matrix_ptr_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_3 : floyd_adjacency_matrix_ptr_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_4 : floyd_adjacency_matrix_ptr_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_5 : floyd_adjacency_matrix_ptr_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_6 : floyd_adjacency_matrix_ptr_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_7 : floyd_adjacency_matrix_ptr_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_8 : floyd_adjacency_matrix_ptr_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_6 : floyd_adjacency_matrix_ptr_safety_wit_6 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_safety_wit_7 : floyd_adjacency_matrix_ptr_safety_wit_7 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_1 : floyd_adjacency_matrix_ptr_entail_wit_1 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_2 : floyd_adjacency_matrix_ptr_entail_wit_2 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_3 : floyd_adjacency_matrix_ptr_entail_wit_3 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_4 : floyd_adjacency_matrix_ptr_entail_wit_4 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_5 : floyd_adjacency_matrix_ptr_entail_wit_5 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_6 : floyd_adjacency_matrix_ptr_entail_wit_6 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_7 : floyd_adjacency_matrix_ptr_entail_wit_7 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_1 : floyd_adjacency_matrix_ptr_entail_wit_8_1 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2 : floyd_adjacency_matrix_ptr_entail_wit_8_2 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3 : floyd_adjacency_matrix_ptr_entail_wit_8_3 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4 : floyd_adjacency_matrix_ptr_entail_wit_8_4 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_9 : floyd_adjacency_matrix_ptr_entail_wit_9 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_entail_wit_10 : floyd_adjacency_matrix_ptr_entail_wit_10 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_return_wit_1 : floyd_adjacency_matrix_ptr_return_wit_1 (programVariables := programVariables)
  proof_of_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal
