import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance prim_adjacency_matrix_return_matrix_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000)) (PreH6 : (PrimEnv g src)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "visited" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** ((( &( "lowcost" ) )) # Ptr |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg vertex_parent (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg vertex_parent (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg vertex_parent (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg vertex_parent (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_17_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  “ False ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_18_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_19_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_20_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_21_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "min" ) )) # Int |-> (1000000000))
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_22_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_23_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_24_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** ((( &( "minIndex" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_25_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** ((( &( "minIndex" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_26_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** ((( &( "minIndex" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_27_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** ((( &( "minIndex" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_28_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH30 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_29_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH30 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_30_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_31_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_32_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_33_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_34_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_35_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_36_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = (0 : Int))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH15 : (min = (0 : Int))) (PreH16 : (minIndex = (0 : Int))) (PreH17 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH19 : (l_edge_parent = (default_edge_list (n)))) (PreH20 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH21 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_37_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH16 : (growing_subgraph_state g s)) (PreH17 : (visited_matches_state g s l_visited)) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent)) (PreH20 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (minIndex ≠ (-1))) (PreH26 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_38_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) > minIndex)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : (min = (0 : Int))) (PreH17 : (minIndex = (0 : Int))) (PreH18 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH22 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ False ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_39_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) > minIndex)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH26 : (minIndex ≠ (-1))) (PreH27 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH30 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ False ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_40_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex >= n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (minIndex ≠ (-1))) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ False ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_41_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex >= n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : (min = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ False ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_42_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : (min = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_43_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (minIndex ≠ (-1))) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_44_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0)) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost0)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost0)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_45_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : (minIndex = (0 : Int))) (PreH17 : (min = (0 : Int))) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH20 : (growing_subgraph_state g s_after)) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH25 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "j" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost0)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_46_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH40 : ((0 : Int) <= j)) (PreH41 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "w" ) )) # Int |-> ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_47_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH35 : ((0 : Int) <= j)) (PreH36 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "w" ) )) # Int |-> ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_48_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH2 : (w ≠ 1000000000)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH20 : (growing_subgraph_state g s)) (PreH21 : (visited_matches_state g s l_visited)) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0)) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = (i + 1))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_49_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH2 : (w ≠ 1000000000)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (i = (0 : Int))) (PreH17 : (minIndex = (0 : Int))) (PreH18 : (min = (0 : Int))) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH21 : (growing_subgraph_state g s_after)) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH26 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH30 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_50_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_51_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_52_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_53_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_54_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_55_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_56_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_57_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_58_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_59_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_60_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_61_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (selected_row))
  ** (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_62_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_63_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_64_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_65_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** ((( &( "selected_row" ) )) # Ptr |-> (row_ptr))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_66_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "min" ) )) # Int |-> (1000000000))
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_67_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "min" ) )) # Int |-> (1000000000))
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_68_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_69_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_70_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_71_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_72_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_73_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_74_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_75_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_76_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_77_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_78_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (ptrArray.undef_full retval n)
  ** ((( &( "mst" ) )) # Ptr |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_79_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = (0 : Int))) (PreH26 : (minIndex = (0 : Int))) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (ptrArray.undef_full retval n)
  ** ((( &( "mst" ) )) # Ptr |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited_2)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost_2)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_80_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (retval))
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (intArray.undef_full retval n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_81_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (intArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_82_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg row_ptr (0 : Int) (j + 1) (row_prefix ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg row_ptr (j + 1) n)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_83_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg row_ptr (0 : Int) (j + 1) (row_prefix ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg row_ptr (j + 1) n)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_84_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (intArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_85_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (intArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_86_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (ptrArray.undef_seg mst i n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_87_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** ((( &( "p" ) )) # Int |-> ((Znth i l_vertex_parent (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n result_matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_88_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_89_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_90_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) > (Znth i l_vertex_parent (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s_after)) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after)) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n result_matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_91_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) > (Znth i l_vertex_parent (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s_after)) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after)) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n result_matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_92_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth i l_vertex_parent (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n result_matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prim_adjacency_matrix_return_matrix_safety_wit_93_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth i l_vertex_parent (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "mst" ) )) # Ptr |-> (mst))
  ** (intPtrArray2.full mst n result_matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (intArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (intArray.full lowcost n l_lowcost)
  ** ((( &( "vertex_parent" ) )) # Ptr |-> (vertex_parent))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000)) (PreH6 : (PrimEnv g src)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (intArray.undef_seg retval (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000)) (PreH6 : (PrimEnv g src)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000)) (PreH6 : (PrimEnv g src)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.seg visited (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (intArray.undef_seg visited (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1))))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) (1000000000) ((0 : Int))))
  ** (intArray.undef_seg retval (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n)))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) (i + 1) ((@repeat_Z Int) (1000000000) ((i + 1))))
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1))))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.undef_full retval n)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg retval (0 : Int) n)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n)))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg vertex_parent (0 : Int) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg vertex_parent (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.seg vertex_parent (0 : Int) (i + 1) ((@repeat_Z Int) ((-1)) ((i + 1))))
  ** (intArray.undef_seg vertex_parent (i + 1) n)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1))))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_7_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_7_boot_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n)))

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_8_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** (intArray.full vertex_parent n ((@repeat_Z Int) ((-1)) (n)))
|--
  EX l_visited : (List Int), EX l_lowcost : (List Int), EX l_vertex_parent : (List Int), EX l_edge_parent : (List E), EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (i_2 = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) ” &&
  “ ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (i_2 = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (i >= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) ” &&
  “ ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> (((Znth j l_lowcost (0 : Int)) = 1000000000) ∧ (j = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> (((Znth j l_lowcost (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_vertex_parent_2 = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (INT_MIN <= (Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int))) ” &&
  “ ((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) <= INT_MAX) ” &&
  “ (((j + 1) = (0 : Int)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = 1000000000) ∧ (j = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 j l_lowcost_2 l_edge_parent_2) ” &&
  “ ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) ” &&
  “ ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 j l_lowcost l_edge_parent_2) ” &&
  “ ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) ” &&
  “ ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH30 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH30 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_vertex_parent_2 = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_vertex_parent_2 = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_vertex_parent_2 = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St, EX u : Int, EX v : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent_2 minIndex u v) ” &&
  “ (min_vertex_in_range g s_2 n 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St, EX u : Int, EX v : Int,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent_2 minIndex u v) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : (min = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0 = (default_edge_list (n))) ” &&
  “ (l_vertex_parent_2 = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent0) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost0)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH2 : (minIndex < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : (min = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX s_2 : St,
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (vertex_parent_matches_edge_parent g src ((@repeat_Z Int) ((-1)) (n)) (default_edge_list (n))) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (minIndex ≠ (-1))) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX u_2 : Int, EX v_2 : Int, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0 l_edge_parent0 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent0) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent0) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost0)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH2 : (minIndex < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH28 : (minIndex ≠ (-1))) (PreH29 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH30 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH31 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH32 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX l_visited_2 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX u_2 : Int, EX v_2 : Int,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent0 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent0) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0)) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost0)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost0)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0)) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost0)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0 l_edge_parent0_2 l_lowcost0 l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : (minIndex = (0 : Int))) (PreH17 : (min = (0 : Int))) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH20 : (growing_subgraph_state g s_after)) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH25 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost0)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : (minIndex = (0 : Int))) (PreH17 : (min = (0 : Int))) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH20 : (growing_subgraph_state g s_after)) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH25 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0)) ,
  TT && emp 
|--
  EX l_edge_parent : (List E), EX s_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) ((0 : Int)))) ” &&
  “ (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (0 : Int) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) ((@repeat_Z Int) ((-1)) (n)) l_edge_parent) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((row_ptr + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost_2) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent_2)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent_2) ((-1)))))
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ (((@Znth Int) (j) (l_vertex_parent) ((-1))) = (Znth j l_vertex_parent (0 : Int))) ” &&
  “ (((@Znth Int) (j) (l_lowcost) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((row_ptr + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost_2) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent_2)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent_2) ((-1)))))
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ (((@Znth Int) (j) (l_vertex_parent_2) ((-1))) = (Znth j l_vertex_parent (0 : Int))) ” &&
  “ (((@Znth Int) (j) (l_lowcost_2) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (minIndex >= INT_MIN)) (PreH6 : (w >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH10 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH11 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (w ≠ 1000000000)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH20 : (src = (0 : Int))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000)) (PreH25 : (PrimEnv g src)) (PreH26 : (i = (0 : Int))) (PreH27 : (minIndex = (0 : Int))) (PreH28 : (min = (0 : Int))) (PreH29 : (s_after = (initSt (g) (src)))) (PreH30 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = 1)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH37 : (l_edge_parent0 = (default_edge_list (n)))) (PreH38 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH39 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH40 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (minIndex >= INT_MIN)) (PreH6 : (w >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH10 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH11 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (w ≠ 1000000000)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH20 : (src = (0 : Int))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000)) (PreH25 : (PrimEnv g src)) (PreH26 : (1 <= i)) (PreH27 : (i < n)) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH29 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH30 : (growing_subgraph_state g s)) (PreH31 : (visited_matches_state g s l_visited)) (PreH32 : ((state_vertex_count (s)) = i)) (PreH33 : (selected_edges_match_state g src s l_edge_parent0)) (PreH34 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH35 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH36 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH37 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH38 : (growing_subgraph_state g s_after)) (PreH39 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH40 : ((state_vertex_count (s_after)) = (i + 1))) (PreH41 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH44 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH45 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH46 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH47 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH10 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH11 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (w ≠ 1000000000)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH20 : (src = (0 : Int))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000)) (PreH25 : (PrimEnv g src)) (PreH26 : (i = (0 : Int))) (PreH27 : (minIndex = (0 : Int))) (PreH28 : (min = (0 : Int))) (PreH29 : (s_after = (initSt (g) (src)))) (PreH30 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = 1)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH37 : (l_edge_parent0 = (default_edge_list (n)))) (PreH38 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH39 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH40 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000)) (PreH17 : (PrimEnv g src)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH10 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH11 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (w ≠ 1000000000)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH20 : (src = (0 : Int))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000)) (PreH25 : (PrimEnv g src)) (PreH26 : (1 <= i)) (PreH27 : (i < n)) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH29 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH30 : (growing_subgraph_state g s)) (PreH31 : (visited_matches_state g s l_visited)) (PreH32 : ((state_vertex_count (s)) = i)) (PreH33 : (selected_edges_match_state g src s l_edge_parent0)) (PreH34 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH35 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH36 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH37 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH38 : (growing_subgraph_state g s_after)) (PreH39 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH40 : ((state_vertex_count (s_after)) = (i + 1))) (PreH41 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH44 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH45 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH46 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH47 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH10 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (w ≠ 1000000000)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= minIndex)) (PreH17 : (minIndex < n)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH19 : (src = (0 : Int))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH23 : (prim_input_weight_bound n 1000000000)) (PreH24 : (PrimEnv g src)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH28 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH29 : (growing_subgraph_state g s)) (PreH30 : (visited_matches_state g s l_visited)) (PreH31 : ((state_vertex_count (s)) = i)) (PreH32 : (selected_edges_match_state g src s l_edge_parent0)) (PreH33 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH34 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH35 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH36 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH37 : (growing_subgraph_state g s_after)) (PreH38 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH39 : ((state_vertex_count (s_after)) = (i + 1))) (PreH40 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH43 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH44 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH45 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH46 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH5 : (((@Znth Int) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH8 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH9 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH10 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (w ≠ 1000000000)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= minIndex)) (PreH17 : (minIndex < n)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH19 : (src = (0 : Int))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH23 : (prim_input_weight_bound n 1000000000)) (PreH24 : (PrimEnv g src)) (PreH25 : (i = (0 : Int))) (PreH26 : (minIndex = (0 : Int))) (PreH27 : (min = (0 : Int))) (PreH28 : (s_after = (initSt (g) (src)))) (PreH29 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = 1)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH36 : (l_edge_parent0 = (default_edge_list (n)))) (PreH37 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH38 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (intArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (intArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
|--
  EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (intArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH23 : (growing_subgraph_state g s)) (PreH24 : (visited_matches_state g s l_visited)) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0)) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH41 : ((0 : Int) <= j)) (PreH42 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = (0 : Int))) (PreH20 : (minIndex = (0 : Int))) (PreH21 : (min = (0 : Int))) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH24 : (growing_subgraph_state g s_after)) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH29 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) ((0 : Int)))) ” &&
  “ (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) l_lowcost l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) l_lowcost) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH40 : ((0 : Int) <= j)) (PreH41 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH40 : ((0 : Int) <= j)) (PreH41 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ (j = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH35 : ((0 : Int) <= j)) (PreH36 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH35 : ((0 : Int) <= j)) (PreH36 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ (j = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after)) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH19 : ((state_vertex_count (s_after)) = (i + 1))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after)) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH19 : ((state_vertex_count (s_after)) = (i + 1))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (i = (0 : Int))) (PreH12 : (minIndex = (0 : Int))) (PreH13 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after)) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH19 : ((state_vertex_count (s_after)) = (i + 1))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (i = (0 : Int))) (PreH12 : (minIndex = (0 : Int))) (PreH13 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after)) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH19 : ((state_vertex_count (s_after)) = (i + 1))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) ((0 : Int)) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_17_1_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = i_2) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_3 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_3) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_3)
  ** (intArray.full lowcost n l_lowcost_3)
  ** (intArray.full vertex_parent n l_vertex_parent_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (state_vertex_count (s))) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_17_2_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = i_2) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_3 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_3) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_3)
  ** (intArray.full lowcost n l_lowcost_3)
  ** (intArray.full vertex_parent n l_vertex_parent_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (state_vertex_count (s))) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_18_1_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited_2) ” &&
  “ ((state_vertex_count (s)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1) - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = (i + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1) - 1))) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_18_2_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited_2) ” &&
  “ ((state_vertex_count (s)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1) - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after)) (PreH16 : (visited_matches_state g s_after l_visited)) (PreH17 : ((state_vertex_count (s_after)) = (i + 1))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = ((0 : Int) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ ((((0 : Int) + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((((0 : Int) + 1) - 1))) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_19_1_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (ptrArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  EX result_matrix : (List (List Int)), EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (result_matrix = (inf_matrix ((0 : Int)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (ptrArray.undef_seg retval (0 : Int) n)
  ** (intPtrArray2.full retval (0 : Int) result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_3)
  ** (intArray.full lowcost n l_lowcost_3)
  ** (intArray.full vertex_parent n l_vertex_parent_3)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_3) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.full retval (0 : Int) (inf_matrix ((0 : Int)) (n) (1000000000)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_19_2_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = (0 : Int))) (PreH26 : (minIndex = (0 : Int))) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (ptrArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  EX result_matrix : (List (List Int)), EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (result_matrix = (inf_matrix ((0 : Int)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (ptrArray.undef_seg retval (0 : Int) n)
  ** (intPtrArray2.full retval (0 : Int) result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_3)
  ** (intArray.full lowcost n l_lowcost_3)
  ** (intArray.full vertex_parent n l_vertex_parent_3)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s)) (PreH12 : (visited_matches_state g s l_visited_2)) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = (0 : Int))) (PreH26 : (minIndex = (0 : Int))) (PreH27 : (src = (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000)) (PreH32 : (PrimEnv g src)) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after l_visited)) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_3) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.full retval (0 : Int) (inf_matrix ((0 : Int)) (n) (1000000000)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_20_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (((mst + (i * sizeof(PTR)))) # Ptr |-> (retval))
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (intArray.undef_full retval n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX row_ptr : Int, EX row_prefix : (List Int), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ” &&
  “ (row_prefix = ((@repeat_Z Int) (1000000000) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.full mst i result_matrix_2)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) (0 : Int) row_prefix)
  ** (intArray.undef_seg row_ptr (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (state_vertex_count (s_after))) ” &&
  “ (prim_state_graph_matches rg_2 s_after) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ ((@List.nil Int) = ((@repeat_Z Int) (1000000000) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_21_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.seg row_ptr (0 : Int) (j + 1) (row_prefix ++ (1000000000 :: (@List.nil Int))))
  ** (intArray.undef_seg row_ptr (j + 1) n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX row_ptr_2 : Int, EX row_prefix_2 : (List Int), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ” &&
  “ (row_prefix_2 = ((@repeat_Z Int) (1000000000) ((j + 1)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.full mst i result_matrix_2)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.seg row_ptr_2 (0 : Int) (j + 1) row_prefix_2)
  ** (intArray.undef_seg row_ptr_2 (j + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (result_matrix : (List (List Int))) (row_prefix : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((((@repeat_Z Int) (1000000000) (j)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((j + 1)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (state_vertex_count (s_after))) ” &&
  “ (prim_state_graph_matches rg_2 s_after) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_22_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (intArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix ((i + 1)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (ptrArray.undef_seg mst (i + 1) n)
  ** (intPtrArray2.full mst (i + 1) result_matrix_2)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intPtrArray2.full mst i result_matrix)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.full mst (i + 1) (inf_matrix ((i + 1)) (n) (1000000000)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_23_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (ptrArray.undef_seg mst i n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX result_matrix_2 : (List (List Int)), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_24_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i l_vertex_parent (0 : Int)) < n)) (PreH2 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (Znth i l_vertex_parent (0 : Int))) ” &&
  “ ((Znth i l_vertex_parent (0 : Int)) < n) ” &&
  “ ((Znth i l_vertex_parent (0 : Int)) = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.missing_i graph n (Znth i l_vertex_parent (0 : Int)) row_ptr matrix)
  ** (((graph + ((Znth i l_vertex_parent (0 : Int)) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (Znth i l_vertex_parent (0 : Int)) matrix __default))
  ** (intPtrArray2.full mst n result_matrix_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH2 : ((Znth i l_vertex_parent (0 : Int)) < n)) (PreH3 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth (Znth i l_vertex_parent (0 : Int)) matrix __default))) (Znth (Znth i l_vertex_parent (0 : Int)) matrix __default))
  ** (intPtrArray2.missing_i graph n (Znth i l_vertex_parent (0 : Int)) row_ptr matrix)
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (Znth i l_vertex_parent (0 : Int))) ” &&
  “ ((Znth i l_vertex_parent (0 : Int)) < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 i) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intPtrArray2.missing_i graph n (Znth i l_vertex_parent (0 : Int)) row_ptr matrix)
  ** (intArray.full row_ptr n (Znth (Znth i l_vertex_parent (0 : Int)) matrix __default))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_25_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (row_ptr : Int) (i : Int) (p : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full row_ptr n (Znth p matrix __default))
  ** (intPtrArray2.missing_i graph n p row_ptr matrix)
  ** (((graph + (p * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX mst_row : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ ((Znth i (Znth p matrix __default) (0 : Int)) = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p mst_row result_matrix_2)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full mst_row n (Znth p result_matrix_2 __default))
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (row_ptr : Int) (i : Int) (p : Int) (mst : Int) (row_ptr_2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full row_ptr_2 ((@Zlength Int) ((Znth p result_matrix __default))) (Znth p result_matrix __default))
  ** (intPtrArray2.missing_i mst n p row_ptr_2 result_matrix)
  ** (intArray.full row_ptr n (Znth p matrix __default))
  ** (intPtrArray2.missing_i graph n p row_ptr matrix)
  ** (((graph + (p * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX result_matrix_2 : (List (List Int)), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p row_ptr_2 result_matrix_2)
  ** (intArray.full row_ptr_2 n (Znth p result_matrix_2 __default))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_26_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full mst_row n ((@replace_Znth Int) (i) (w) ((Znth p result_matrix __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p mst_row result_matrix)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX mst_row_2 : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row_2 (set_matrix_entry (result_matrix_2) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row_2))
  ** (intArray.full mst_row_2 n (Znth i (set_matrix_entry (result_matrix_2) (p) (i) (w)) __default))
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full mst_row n ((@replace_Znth Int) (i) (w) ((Znth p result_matrix __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p mst_row result_matrix)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
|--
  EX result_matrix_2 : (List (List Int)), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX mst_row_2 : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row_2 (set_matrix_entry (result_matrix_2) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row_2))
  ** (intArray.full mst_row_2 n (Znth i (set_matrix_entry (result_matrix_2) (p) (i) (w)) __default))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_27_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full mst_row n ((@replace_Znth Int) (p) (w) ((Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)))
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full mst_row n ((@replace_Znth Int) (p) (w) ((Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row))
|--
  EX result_matrix_2 : (List (List Int)), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) l_vertex_parent l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)))
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_28_1_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (p : Int) (w : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (state_vertex_count (s_after))) ” &&
  “ (prim_state_graph_matches rg_2 s_after) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g (0 : Int) matrix (set_undirected_matrix_entry (result_matrix) ((Znth i l_vertex_parent (0 : Int))) (i) ((Znth i (Znth (Znth i l_vertex_parent (0 : Int)) matrix __default) (0 : Int)))) l_vertex_parent l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_28_2_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((0 : Int) > (Znth i l_vertex_parent (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s_after)) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after)) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) ,
forall (PreH1 : ((0 : Int) > (Znth i l_vertex_parent (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (growing_subgraph_state g s_after)) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after)) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (state_vertex_count (s_after))) ” &&
  “ (prim_state_graph_matches rg_2 s_after) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g (0 : Int) matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_entail_wit_28_3_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth i l_vertex_parent (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (result_matrix : (List (List Int))) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) ,
forall (PreH1 : ((Znth i l_vertex_parent (0 : Int)) >= n)) (PreH2 : ((0 : Int) <= (Znth i l_vertex_parent (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (state_vertex_count (s_after))) ” &&
  “ (prim_state_graph_matches rg_2 s_after) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g (0 : Int) l_vertex_parent l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g (0 : Int) matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_return_wit_1_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_vertex_parent : (List Int)) (result_matrix : (List (List Int))) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
|--
  EX rg_2 : G, EX result_matrix_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_matrix_matches result_matrix_2 rg_2 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_vertex_parent : (List Int)) (result_matrix : (List (List Int))) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX rg_2 : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_matrix_matches result_matrix rg_2 1000000000) ”
  &&  emp
)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000)) (PreH6 : (PrimEnv g src)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (n > (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((visited + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg visited (i + 1) n)
  ** (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (intArray.undef_seg visited i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg lowcost (i + 1) n)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (intArray.undef_seg lowcost i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (n > (0 : Int)) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((vertex_parent + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg vertex_parent (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg vertex_parent i n)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (((lowcost + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lowcost (0 : Int) (0 : Int) n ((@repeat_Z Int) (1000000000) (n)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (intArray.seg vertex_parent (0 : Int) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (((visited + (j * sizeof(INT)))) # Int |-> ((Znth j l_visited (0 : Int))))
  ** (intArray.missing_i visited j (0 : Int) n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = i) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ”
  &&  (((visited + (j * sizeof(INT)))) # Int |-> ((Znth j l_visited (0 : Int))))
  ** (intArray.missing_i visited j (0 : Int) n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH30 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((Znth j l_visited (0 : Int)) = (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = i) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((Znth j l_visited (0 : Int)) = (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = (0 : Int))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH18 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH20 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((Znth j l_lowcost (0 : Int)) < min) ” &&
  “ ((Znth j l_visited (0 : Int)) = (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000)) (PreH13 : (PrimEnv g src)) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH19 : (growing_subgraph_state g s)) (PreH20 : (visited_matches_state g s l_visited)) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent)) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (lowcost_sum_matches_state s l_lowcost)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH31 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (intArray.full lowcost n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((Znth j l_lowcost (0 : Int)) < min) ” &&
  “ ((Znth j l_visited (0 : Int)) = (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = i) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int |-> ((Znth j l_lowcost (0 : Int))))
  ** (intArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : (min = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (minIndex < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_vertex_parent = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (((visited + (minIndex * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH24 : (lowcost_sum_matches_state s l_lowcost)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH27 : (minIndex ≠ (-1))) (PreH28 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (minIndex < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = i) ” &&
  “ (selected_edges_match_state g src s l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent minIndex u v) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent) ”
  &&  (((visited + (minIndex * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH40 : ((0 : Int) <= j)) (PreH41 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = i) ” &&
  “ (selected_edges_match_state g src s l_edge_parent0) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0 minIndex u v) ” &&
  “ (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent0) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |-> ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH35 : ((0 : Int) <= j)) (PreH36 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0 = (default_edge_list (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |-> ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (intPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ ((sizeof(PTR) * n) = (sizeof(PTR) * n)) ” &&
  “ (i_2 >= n) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited_2) ” &&
  “ ((state_vertex_count (s)) = i_2) ” &&
  “ (selected_edges_match_state g src s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_vertex_parent_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited_2)) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2)) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = (0 : Int))) (PreH25 : (minIndex = (0 : Int))) (PreH26 : (src = (0 : Int))) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000)) (PreH31 : (PrimEnv g src)) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after l_visited)) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ ((sizeof(PTR) * n) = (sizeof(PTR) * n)) ” &&
  “ (i_2 >= n) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited_2) ” &&
  “ ((state_vertex_count (s)) = i_2) ” &&
  “ (selected_edges_match_state g src s l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited_2)
  ** (intArray.full lowcost n l_lowcost_2)
  ** (intArray.full vertex_parent n l_vertex_parent_2)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (ptrArray.undef_seg mst i n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (n > (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (ptrArray.undef_seg mst i n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) (retval : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intArray.undef_full retval n)
  ** (ptrArray.undef_seg mst i n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((mst + (i * sizeof(PTR)))) # Ptr |->_)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (intArray.undef_full retval n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (row_ptr : Int) (row_prefix : (List Int)) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (j : Int) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Int) (1000000000) (j)))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (intArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ” &&
  “ (row_prefix = ((@repeat_Z Int) (1000000000) (j))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg row_ptr (j + 1) n)
  ** (intPtrArray2.full mst i result_matrix)
  ** (ptrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.seg row_ptr (0 : Int) j row_prefix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((vertex_parent + (i * sizeof(INT)))) # Int |-> ((Znth i l_vertex_parent (0 : Int))))
  ** (intArray.missing_i vertex_parent i (0 : Int) n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (row_ptr : Int) (i : Int) (p : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (growing_subgraph_state g s_after)) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after)) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (intPtrArray2.missing_i graph n p row_ptr matrix)
  ** (((graph + (p * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth p matrix __default))
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((row_ptr + (i * sizeof(INT)))) # Int |-> ((Znth i (Znth p matrix __default) (0 : Int))))
  ** (intArray.missing_i row_ptr i (0 : Int) n (Znth p matrix __default))
  ** (intPtrArray2.missing_i graph n p row_ptr matrix)
  ** (((graph + (p * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p mst_row result_matrix)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full mst_row n (Znth p result_matrix __default))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((mst_row + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i mst_row i (0 : Int) n (Znth p result_matrix __default))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n p mst_row result_matrix)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (result_matrix : (List (List Int))) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (l_edge_parent : (List E)) (s_after : St) (rg : G) (mst_row : Int) (i : Int) (p : Int) (w : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix __default) (0 : Int)))) (PreH6 : (p = (Znth i l_vertex_parent (0 : Int)))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (growing_subgraph_state g s_after)) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after)) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full mst_row n (Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) __default))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (((mst_row + (p * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i mst_row p (0 : Int) n (Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) __default))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (result_matrix : (List (List Int))) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (visited : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full visited n l_visited)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_lowcost : (List Int)) (l_vertex_parent : (List Int)) (result_matrix : (List (List Int))) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (lowcost : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full lowcost n l_lowcost)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full lowcost n l_lowcost)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)

noncomputable def prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_vertex_parent : (List Int)) (result_matrix : (List (List Int))) (l_edge_parent : (List E)) (s_after : St) (rg : G) (i : Int) (mst : Int) (vertex_parent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR)) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s_after)) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after)) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent)) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)
  ** (intArray.full vertex_parent n l_vertex_parent)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ ((state_vertex_count (s_after)) = n) ” &&
  “ (prim_state_graph_matches rg s_after) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full mst n result_matrix)

noncomputable def prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix : (List (List Int))) (g : G) (src : Int) (n : Int) (graph : Int) ,
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix))
|--
  EX matrix_2 : (List (List Int)),
  EX g_2 : G,
  EX src_2 : Int,
  EX X : (Unit -> (St -> Prop)),
  (“ (src_2 = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g_2 src_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2))
  **
  (ALL retval : Int,
  (EX rg_2 : G, EX result_matrix_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_matrix_matches result_matrix_2 rg_2 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2)
  ** (intPtrArray2.full retval n result_matrix_2))
  -*
  (EX rg : G, EX result_matrix : (List (List Int)),
  “ (return_is_mst g rg) ” &&
  “ (prim_result_matrix_matches result_matrix rg 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full retval n result_matrix)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_1 : prim_adjacency_matrix_return_matrix_safety_wit_1 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_2 : prim_adjacency_matrix_return_matrix_safety_wit_2 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_3 : prim_adjacency_matrix_return_matrix_safety_wit_3 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_4 : prim_adjacency_matrix_return_matrix_safety_wit_4 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_5 : prim_adjacency_matrix_return_matrix_safety_wit_5 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_6 : prim_adjacency_matrix_return_matrix_safety_wit_6 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_7 : prim_adjacency_matrix_return_matrix_safety_wit_7 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_8 : prim_adjacency_matrix_return_matrix_safety_wit_8 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_9 : prim_adjacency_matrix_return_matrix_safety_wit_9 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_10 : prim_adjacency_matrix_return_matrix_safety_wit_10 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_11 : prim_adjacency_matrix_return_matrix_safety_wit_11 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_12 : prim_adjacency_matrix_return_matrix_safety_wit_12 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_13 : prim_adjacency_matrix_return_matrix_safety_wit_13 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_14 : prim_adjacency_matrix_return_matrix_safety_wit_14 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_15 : prim_adjacency_matrix_return_matrix_safety_wit_15 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_16 : prim_adjacency_matrix_return_matrix_safety_wit_16 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_17_boot : prim_adjacency_matrix_return_matrix_safety_wit_17_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_18_boot : prim_adjacency_matrix_return_matrix_safety_wit_18_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_19_boot : prim_adjacency_matrix_return_matrix_safety_wit_19_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_20_boot : prim_adjacency_matrix_return_matrix_safety_wit_20_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_21_boot : prim_adjacency_matrix_return_matrix_safety_wit_21_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_22_boot : prim_adjacency_matrix_return_matrix_safety_wit_22_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_23_boot : prim_adjacency_matrix_return_matrix_safety_wit_23_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_24_boot : prim_adjacency_matrix_return_matrix_safety_wit_24_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_25_boot : prim_adjacency_matrix_return_matrix_safety_wit_25_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_26_boot : prim_adjacency_matrix_return_matrix_safety_wit_26_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_27_boot : prim_adjacency_matrix_return_matrix_safety_wit_27_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_28_boot : prim_adjacency_matrix_return_matrix_safety_wit_28_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_29_boot : prim_adjacency_matrix_return_matrix_safety_wit_29_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_30_boot : prim_adjacency_matrix_return_matrix_safety_wit_30_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_31_boot : prim_adjacency_matrix_return_matrix_safety_wit_31_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_32_boot : prim_adjacency_matrix_return_matrix_safety_wit_32_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_33_boot : prim_adjacency_matrix_return_matrix_safety_wit_33_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_34_boot : prim_adjacency_matrix_return_matrix_safety_wit_34_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_35_boot : prim_adjacency_matrix_return_matrix_safety_wit_35_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_36_boot : prim_adjacency_matrix_return_matrix_safety_wit_36_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_37_boot : prim_adjacency_matrix_return_matrix_safety_wit_37_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_38_boot : prim_adjacency_matrix_return_matrix_safety_wit_38_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_39_boot : prim_adjacency_matrix_return_matrix_safety_wit_39_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_40_boot : prim_adjacency_matrix_return_matrix_safety_wit_40_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_41_boot : prim_adjacency_matrix_return_matrix_safety_wit_41_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_42_boot : prim_adjacency_matrix_return_matrix_safety_wit_42_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_43_boot : prim_adjacency_matrix_return_matrix_safety_wit_43_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_44_boot : prim_adjacency_matrix_return_matrix_safety_wit_44_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_45_boot : prim_adjacency_matrix_return_matrix_safety_wit_45_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_46_boot : prim_adjacency_matrix_return_matrix_safety_wit_46_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_47_boot : prim_adjacency_matrix_return_matrix_safety_wit_47_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_48_boot : prim_adjacency_matrix_return_matrix_safety_wit_48_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_49_boot : prim_adjacency_matrix_return_matrix_safety_wit_49_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_50_boot : prim_adjacency_matrix_return_matrix_safety_wit_50_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_51_boot : prim_adjacency_matrix_return_matrix_safety_wit_51_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_52_boot : prim_adjacency_matrix_return_matrix_safety_wit_52_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_53_boot : prim_adjacency_matrix_return_matrix_safety_wit_53_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_54_boot : prim_adjacency_matrix_return_matrix_safety_wit_54_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_55_boot : prim_adjacency_matrix_return_matrix_safety_wit_55_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_56_boot : prim_adjacency_matrix_return_matrix_safety_wit_56_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_57_boot : prim_adjacency_matrix_return_matrix_safety_wit_57_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_58_boot : prim_adjacency_matrix_return_matrix_safety_wit_58_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_59_boot : prim_adjacency_matrix_return_matrix_safety_wit_59_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_60_boot : prim_adjacency_matrix_return_matrix_safety_wit_60_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_61_boot : prim_adjacency_matrix_return_matrix_safety_wit_61_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_62_boot : prim_adjacency_matrix_return_matrix_safety_wit_62_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_63_boot : prim_adjacency_matrix_return_matrix_safety_wit_63_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_64_boot : prim_adjacency_matrix_return_matrix_safety_wit_64_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_65_boot : prim_adjacency_matrix_return_matrix_safety_wit_65_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_66_running : prim_adjacency_matrix_return_matrix_safety_wit_66_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_67_running : prim_adjacency_matrix_return_matrix_safety_wit_67_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_68_running : prim_adjacency_matrix_return_matrix_safety_wit_68_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_69_running : prim_adjacency_matrix_return_matrix_safety_wit_69_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_70_running : prim_adjacency_matrix_return_matrix_safety_wit_70_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_71_running : prim_adjacency_matrix_return_matrix_safety_wit_71_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_72_running : prim_adjacency_matrix_return_matrix_safety_wit_72_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_73_running : prim_adjacency_matrix_return_matrix_safety_wit_73_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_74_boot : prim_adjacency_matrix_return_matrix_safety_wit_74_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_75_boot : prim_adjacency_matrix_return_matrix_safety_wit_75_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_76_boot : prim_adjacency_matrix_return_matrix_safety_wit_76_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_77_boot : prim_adjacency_matrix_return_matrix_safety_wit_77_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_78_running : prim_adjacency_matrix_return_matrix_safety_wit_78_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_79_running : prim_adjacency_matrix_return_matrix_safety_wit_79_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_80_running : prim_adjacency_matrix_return_matrix_safety_wit_80_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_81_running : prim_adjacency_matrix_return_matrix_safety_wit_81_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_82_running : prim_adjacency_matrix_return_matrix_safety_wit_82_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_83_running : prim_adjacency_matrix_return_matrix_safety_wit_83_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_84_running : prim_adjacency_matrix_return_matrix_safety_wit_84_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_85_running : prim_adjacency_matrix_return_matrix_safety_wit_85_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_86_running : prim_adjacency_matrix_return_matrix_safety_wit_86_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_87_running : prim_adjacency_matrix_return_matrix_safety_wit_87_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_88_running : prim_adjacency_matrix_return_matrix_safety_wit_88_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_89_running : prim_adjacency_matrix_return_matrix_safety_wit_89_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_90_running : prim_adjacency_matrix_return_matrix_safety_wit_90_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_91_running : prim_adjacency_matrix_return_matrix_safety_wit_91_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_92_running : prim_adjacency_matrix_return_matrix_safety_wit_92_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_safety_wit_93_running : prim_adjacency_matrix_return_matrix_safety_wit_93_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_1 : prim_adjacency_matrix_return_matrix_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_2 : prim_adjacency_matrix_return_matrix_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_3 : prim_adjacency_matrix_return_matrix_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_4 : prim_adjacency_matrix_return_matrix_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_5 : prim_adjacency_matrix_return_matrix_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_6 : prim_adjacency_matrix_return_matrix_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_7 : prim_adjacency_matrix_return_matrix_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1 : prim_adjacency_matrix_return_matrix_entail_wit_1 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2 : prim_adjacency_matrix_return_matrix_entail_wit_2 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3 : prim_adjacency_matrix_return_matrix_entail_wit_3 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4 : prim_adjacency_matrix_return_matrix_entail_wit_4 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5 : prim_adjacency_matrix_return_matrix_entail_wit_5 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6 : prim_adjacency_matrix_return_matrix_entail_wit_6 (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_7_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_8_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_1_running : prim_adjacency_matrix_return_matrix_entail_wit_17_1_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_2_running : prim_adjacency_matrix_return_matrix_entail_wit_17_2_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_1_running : prim_adjacency_matrix_return_matrix_entail_wit_18_1_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_2_running : prim_adjacency_matrix_return_matrix_entail_wit_18_2_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_1_running : prim_adjacency_matrix_return_matrix_entail_wit_19_1_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_2_running : prim_adjacency_matrix_return_matrix_entail_wit_19_2_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_20_running : prim_adjacency_matrix_return_matrix_entail_wit_20_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_21_running : prim_adjacency_matrix_return_matrix_entail_wit_21_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_22_running : prim_adjacency_matrix_return_matrix_entail_wit_22_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_23_running : prim_adjacency_matrix_return_matrix_entail_wit_23_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_24_running : prim_adjacency_matrix_return_matrix_entail_wit_24_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_25_running : prim_adjacency_matrix_return_matrix_entail_wit_25_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_26_running : prim_adjacency_matrix_return_matrix_entail_wit_26_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_27_running : prim_adjacency_matrix_return_matrix_entail_wit_27_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_1_running : prim_adjacency_matrix_return_matrix_entail_wit_28_1_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_2_running : prim_adjacency_matrix_return_matrix_entail_wit_28_2_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_3_running : prim_adjacency_matrix_return_matrix_entail_wit_28_3_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_return_wit_1_running : prim_adjacency_matrix_return_matrix_return_wit_1_running (programVariables := programVariables)
  proof_of_prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec : prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal
