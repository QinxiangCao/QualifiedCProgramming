import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program
open MonadLib
open Kosaraju
open SumLib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance dfs1_h_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.dfs1.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL g : AdjGraph,
ALL radj_col_l : (List Int),
ALL radj_row_l : (List Int),
ALL vis1_l : (List Int),
ALL fin_l : (List Int),
ALL timer_v : Int,
ALL X : ((B) -> (KSt -> Prop)),
ALL f : (Unit -> ( MonadLib.MonadErr.M  KSt (B))),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** ((timer_p) # Int |-> (timer_v))))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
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
  ** ((timer_p) # Int |-> (timer_v_)))) F)

noncomputable def FnPtrSpec.dfs1.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.bind_spec (programVariables := programVariables))

noncomputable def Specs.dfs1.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL radj_col_l : (List Int),
ALL radj_row_l : (List Int),
ALL vis1_l : (List Int),
ALL fin_l : (List Int),
ALL timer_v : Int,
ALL X : (Unit -> (KSt -> Prop)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** ((timer_p) # Int |-> (timer_v))))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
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
  ** ((timer_p) # Int |-> (timer_v_)))) F)

noncomputable def FnPtrSpec.dfs1.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.high_level_spec (programVariables := programVariables))

noncomputable def Specs.dfs1.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : AdjGraph,
ALL radj_col_l : (List Int),
ALL radj_row_l : (List Int),
ALL vis1_l : (List Int),
ALL fin_l : (List Int),
ALL timer_v : Int,
ALL X : (Unit -> (KSt -> Prop)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) =>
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
  ** ((timer_p) # Int |-> (timer_v))))
(fun ((u, (n, (radj_col, (radj_row, (vis1, (fin, timer_p)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX vis1_l_ : (List Int), EX fin_l_ : (List Int), EX timer_v_ : Int,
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
  ** ((timer_p) # Int |-> (timer_v_)))) F)

noncomputable def FnPtrSpec.dfs1.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dfs1" ) ) (Specs.dfs1.low_level_spec (programVariables := programVariables))

namespace Specs
noncomputable def dfs1_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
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

noncomputable def dfs1_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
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

structure Spec_Correct [programVariables : CEnv] : Prop where
  proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec (programVariables := programVariables)
end Specs
end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec
