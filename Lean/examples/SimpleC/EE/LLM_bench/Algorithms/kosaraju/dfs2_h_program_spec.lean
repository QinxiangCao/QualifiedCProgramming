import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program
open MonadLib
open Kosaraju
open SumLib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance dfs2_h_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.dfs2.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL vis2_l : (List Int),
ALL sid_l : (List Int),
ALL root_v : Int,
ALL root0 : Int,
ALL X : ((B) -> (KSt -> Prop)),
ALL f : (Unit -> ( MonadLib.MonadErr.M  KSt (B))),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full sid n sid_l)))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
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
  ** (intArray.full sid n sid_l_))) F)

noncomputable def FnPtrSpec.dfs2.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.bind_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL vis2_l : (List Int),
ALL sid_l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full sid n sid_l))))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root u n) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l_)
  ** (intArray.full sid n sid_l_))) F)

noncomputable def FnPtrSpec.dfs2.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.high_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL vis2_l : (List Int),
ALL sid_l : (List Int),
ALL root_v : Int,
ALL X : (Unit -> (KSt -> Prop)),
ALL root0 : Int,
ALL n0 : Int,
ALL u0 : Int,
ALL fadj_col0 : Int,
ALL fadj_row0 : Int,
ALL vis20 : Int,
ALL sid0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  ((“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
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
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l))
  ||
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l) ” &&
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
  &&  (intArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (intArray.full fadj_row (n + 1) fadj_row_l)
  ** (intArray.full vis2 n vis2_l)
  ** (intArray.full sid n sid_l))))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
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
  ** (intArray.full sid0 n0 sid_l_))) F)

noncomputable def FnPtrSpec.dfs2.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.low_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs2.phase2_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL fadj_col_l : (List Int),
ALL fadj_row_l : (List Int),
ALL vis1_l : (List Int),
ALL vis2_l : (List Int),
ALL sid_before_l : (List Int),
ALL sid_l : (List Int),
ALL fin_l : (List Int),
ALL order_l : (List Int),
ALL timer_v : Int,
ALL k : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full sid n sid_l)))
(fun ((root, (u, (n, (fadj_col, (fadj_row, (vis2, sid)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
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
  ** (intArray.full sid n sid_l_))) F)

noncomputable def FnPtrSpec.dfs2.phase2_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs2" ) ) (Specs.dfs2.phase2_spec (programVariables := programVariables))

namespace Specs
noncomputable def dfs2_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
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

noncomputable def dfs2_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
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

noncomputable def dfs2_low_level_spec_entail_phase2_spec [programVariables : CEnv] : Prop :=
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

structure Spec_Correct [programVariables : CEnv] : Prop where
  proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec (programVariables := programVariables)
end Specs
end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec
