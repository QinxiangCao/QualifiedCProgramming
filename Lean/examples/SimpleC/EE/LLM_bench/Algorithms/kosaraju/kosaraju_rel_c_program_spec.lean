import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program_spec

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

local instance kosaraju_rel_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.kosaraju.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL sid_l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((n, (fadj_col, (fadj_row, sid))) : Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ ((m_of (fadj_row_l)) > (0 : Int)) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l)))
(fun ((n, (fadj_col, (fadj_row, sid))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX sid_l_ : (List Int),
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_l_) ((0 : Int))) = ((@Znth Int) (v) (sid_l_) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_l_) ((0 : Int))) = ((@Znth Int) (v) (sid_l_) ((0 : Int)))))))) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full sid n sid_l_))) F)

noncomputable def FnPtrSpec.kosaraju.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "kosaraju" ) ) (Specs.kosaraju.high_level_spec (programVariables := programVariables))

noncomputable def Specs.transpose.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL radj_col_l : (List Int),
ALL radj_row_l : (List Int),
ALL pos_l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((n, (m, (fadj_col, (fadj_row, (radj_col, (radj_row, pos)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full pos n pos_l)))
(fun ((n, (m, (fadj_col, (fadj_row, (radj_col, (radj_row, pos)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX radj_col_l_ : (List Int), EX radj_row_l_ : (List Int), EX pos_l_ : (List Int),
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_))) F)

noncomputable def FnPtrSpec.transpose.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "transpose" ) ) (Specs.transpose.low_level_spec (programVariables := programVariables))

noncomputable def Specs.transpose.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL radj_col_l : (List Int),
ALL radj_row_l : (List Int),
ALL pos_l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((n, (m, (fadj_col, (fadj_row, (radj_col, (radj_row, pos)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full pos n pos_l)))
(fun ((n, (m, (fadj_col, (fadj_row, (radj_col, (radj_row, pos)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX radj_col_l_ : (List Int), EX radj_row_l_ : (List Int), EX pos_l_ : (List Int),
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (intArray.full radj_row (n + 1) radj_row_l_)
  ** (intArray.full pos n pos_l_))) F)

noncomputable def FnPtrSpec.transpose.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "transpose" ) ) (Specs.transpose.high_level_spec (programVariables := programVariables))

noncomputable def Specs.free_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (a : Int) =>
  ((intArray.full a n l)))
(fun (a : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_int_array" ) ) (Specs.free_int_array.default (programVariables := programVariables))

noncomputable def Specs.malloc_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (n : Int) =>
  (“ (n > (0 : Int)) ”
  &&  emp))
(fun (n : Int) (retval : Int) =>
  (EX l : (List Int),
  “ (((@Zlength Int) (l)) = n) ”
  &&  (intArray.full retval n l))) F)

noncomputable def FnPtrSpec.malloc_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_int_array" ) ) (Specs.malloc_int_array.default (programVariables := programVariables))

noncomputable def Specs.dfs2.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.bind_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs2.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.bind_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.phase2_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.phase2_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs2.phase2_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.phase2_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.high_level_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs2.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.high_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.low_level_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs2.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.low_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs1.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.bind_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs1.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.bind_spec (programVariables := programVariables))

noncomputable def Specs.dfs1.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.high_level_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs1.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.high_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs1.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.low_level_spec (programVariables := programVariables)

noncomputable def FnPtrSpec.dfs1.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.low_level_spec (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_c_program_spec
