import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program_spec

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

local instance prim_adjacency_matrix_return_matrix_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.prim_adjacency_matrix_return_matrix.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))], (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL matrix : (List (List Int)),
ALL g : G,
ALL src : Int,
ALL X : (Unit -> (St -> Prop)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))], (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32)))))
(fun ((n, graph) : Int × Int) =>
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)))
(fun ((n, graph) : Int × Int) (retval : Int) =>
  (EX rg : G, EX result_matrix : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_matrix_matches result_matrix rg 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full retval n result_matrix))) F)

noncomputable def FnPtrSpec.prim_adjacency_matrix_return_matrix.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "prim_adjacency_matrix_return_matrix" ) ) (Specs.prim_adjacency_matrix_return_matrix.low_level_spec (programVariables := programVariables))

noncomputable def Specs.prim_adjacency_matrix_return_matrix.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))], (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL matrix : (List (List Int)),
ALL g : G,
ALL src : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32))))], (CT_pointer (CT_pointer (CT_basic (CT_int Signed I32)))))
(fun ((n, graph) : Int × Int) =>
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)))
(fun ((n, graph) : Int × Int) (retval : Int) =>
  (EX rg : G, EX result_matrix : (List (List Int)),
  “ (return_is_mst g rg) ” &&
  “ (prim_result_matrix_matches result_matrix rg 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (intPtrArray2.full retval n result_matrix))) F)

noncomputable def FnPtrSpec.prim_adjacency_matrix_return_matrix.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "prim_adjacency_matrix_return_matrix" ) ) (Specs.prim_adjacency_matrix_return_matrix.high_level_spec (programVariables := programVariables))

noncomputable def Specs.free_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (a : Int) =>
  ((intArray.full a n l)))
(fun (a : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_int_array" ) ) (Specs.free_int_array.default (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_ptr [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ ((cap * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (size = (sizeof(PTR) * cap)) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (ptrArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_ptr [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_ptr (programVariables := programVariables))

noncomputable def Specs.malloc_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (n : Int) =>
  (“ (n > (0 : Int)) ”
  &&  emp))
(fun (n : Int) (retval : Int) =>
  ((intArray.undef_full retval n))) F)

noncomputable def FnPtrSpec.malloc_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_int_array" ) ) (Specs.malloc_int_array.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program_spec
